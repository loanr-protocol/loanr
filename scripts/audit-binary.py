#!/usr/bin/env python3
"""Static audit of the compiled loanr sBPF binary (build/loanr.so).

Checks, with no dependencies beyond Python 3:
  1. file size and SHA-256 equal the published values (the bytes deployed at
     3r1UhB9X1UptGmX7vbVLw4MovTGEixGwfT8aqSqxuRbo);
  2. ELF header: ELF64, little endian, DYN, machine BPF, sBPF version flags;
  3. sections and program headers: lists every section, counts writable
     allocated sections (.data/.bss style globals) and writable LOAD segments;
  4. relocations and dynamic section (a static sBPF program has neither);
  5. every call instruction in .text, decoded with lddw (16-byte) awareness:
     syscall calls (src register 0, immediate = murmur3 hash of the syscall
     name), internal calls (src register 1) and indirect calls (callx).

Usage: python3 scripts/audit-binary.py [path/to/loanr.so]
Exit code 0 only if every check passes.
"""
import hashlib, os, struct, sys

EXPECTED_SHA256 = "e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249"
EXPECTED_SIZE = 29144

SYSCALLS = """abort sol_panic_ sol_log_ sol_log_64_ sol_log_compute_units_ sol_log_pubkey
sol_create_program_address sol_try_find_program_address sol_sha256 sol_keccak256
sol_secp256k1_recover sol_blake3 sol_curve_validate_point sol_curve_group_op
sol_curve_multiscalar_mul sol_memcpy_ sol_memmove_ sol_memcmp_ sol_memset_
sol_invoke_signed_c sol_invoke_signed_rust sol_alloc_free_ sol_set_return_data
sol_get_return_data sol_log_data sol_get_processed_sibling_instruction
sol_get_stack_height sol_get_clock_sysvar sol_get_epoch_schedule_sysvar
sol_get_rent_sysvar sol_get_last_restart_slot sol_get_epoch_rewards_sysvar
sol_get_fees_sysvar sol_get_sysvar sol_get_epoch_stake sol_poseidon
sol_alt_bn128_group_op sol_alt_bn128_compression sol_big_mod_exp
sol_remaining_compute_units sol_get_cpi_return_data""".split()


def murmur3_32(key: bytes, seed: int = 0) -> int:
    m = 0xFFFFFFFF
    c1, c2 = 0xCC9E2D51, 0x1B873593
    h = seed
    n = len(key) // 4
    for i in range(n):
        k = struct.unpack_from("<I", key, i * 4)[0]
        k = (k * c1) & m
        k = ((k << 15) | (k >> 17)) & m
        k = (k * c2) & m
        h ^= k
        h = ((h << 13) | (h >> 19)) & m
        h = (h * 5 + 0xE6546B64) & m
    tail = key[n * 4:]
    k = 0
    if len(tail) >= 3:
        k ^= tail[2] << 16
    if len(tail) >= 2:
        k ^= tail[1] << 8
    if len(tail) >= 1:
        k ^= tail[0]
        k = (k * c1) & m
        k = ((k << 15) | (k >> 17)) & m
        k = (k * c2) & m
        h ^= k
    h ^= len(key)
    h ^= h >> 16
    h = (h * 0x85EBCA6B) & m
    h ^= h >> 13
    h = (h * 0xC2B2AE35) & m
    h ^= h >> 16
    return h


HASH_TO_NAME = {murmur3_32(s.encode()): s for s in SYSCALLS}

SHT = {0: "NULL", 1: "PROGBITS", 2: "SYMTAB", 3: "STRTAB", 4: "RELA", 6: "DYNAMIC", 8: "NOBITS", 9: "REL"}
PT = {1: "LOAD", 2: "DYNAMIC"}


def flags_str(f):
    return ("W" if f & 1 else "") + ("A" if f & 2 else "") + ("X" if f & 4 else "") or "-"


def main() -> int:
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(root, "build", "loanr.so")
    b = open(path, "rb").read()
    ok = True

    def check(label, cond, detail=""):
        nonlocal ok
        print(f"{'PASS' if cond else 'FAIL'}  {label}{': ' + detail if detail else ''}")
        ok = ok and cond

    print("loanr sBPF binary audit")
    print(f"file: build/loanr.so" if len(sys.argv) <= 1 else f"file: {os.path.basename(path)}")
    sha = hashlib.sha256(b).hexdigest()
    check("file size", len(b) == EXPECTED_SIZE, f"{len(b)} bytes (expected {EXPECTED_SIZE})")
    check("sha256", sha == EXPECTED_SHA256, sha)

    check("ELF magic", b[:4] == b"\x7fELF")
    check("ELF64 little endian", b[4] == 2 and b[5] == 1)
    e_type, e_machine = struct.unpack_from("<HH", b, 16)
    e_entry, e_phoff, e_shoff = struct.unpack_from("<QQQ", b, 24)
    e_flags = struct.unpack_from("<I", b, 48)[0]
    e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHHHH", b, 54)
    check("type DYN", e_type == 3, f"e_type={e_type}")
    check("machine BPF", e_machine == 247, f"e_machine={e_machine}")
    print(f"      entry 0x{e_entry:x}, e_flags 0x{e_flags:x} (sBPF version {e_flags & 0xff})")

    # sections
    secs = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        name, typ, flags, addr, soff, size, link, info, align, entsize = struct.unpack_from("<IIQQQQIIQQ", b, off)
        secs.append(dict(name=name, type=typ, flags=flags, addr=addr, off=soff, size=size))
    shstr = secs[e_shstrndx]
    def sname(n):
        end = b.index(b"\0", shstr["off"] + n)
        return b[shstr["off"] + n:end].decode()
    print("sections:")
    writable_alloc = []
    for i, s in enumerate(secs):
        nm = sname(s["name"])
        s["nm"] = nm
        print(f"  [{i}] {nm or '(none)':<10} {SHT.get(s['type'], hex(s['type'])):<9} flags {flags_str(s['flags']):<3} off 0x{s['off']:x} size 0x{s['size']:x} ({s['size']})")
        if s["flags"] & 1 and s["flags"] & 2:
            writable_alloc.append(nm)
    names = [s["nm"] for s in secs]
    check("no writable allocated sections (.data, .bss, .rodata globals)", not writable_alloc and not any(n in names for n in (".data", ".bss", ".data.rel.ro")), f"writable allocated: {writable_alloc or 'none'}")
    reloc = [s["nm"] for s in secs if s["type"] in (4, 9)]
    check("no relocation sections", not reloc, f"{reloc or 'none'}")
    check("no dynamic section", not any(s["type"] == 6 for s in secs))

    print("program headers:")
    writable_loads = 0
    loads = 0
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_off, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from("<IIQQQQQQ", b, off)
        print(f"  [{i}] {PT.get(p_type, hex(p_type)):<8} flags {('R' if p_flags & 4 else '') + ('W' if p_flags & 2 else '') + ('E' if p_flags & 1 else ''):<3} off 0x{p_off:x} vaddr 0x{p_vaddr:x} filesz 0x{p_filesz:x} memsz 0x{p_memsz:x}")
        if p_type == 1:
            loads += 1
            if p_flags & 2:
                writable_loads += 1
            if p_memsz != p_filesz:
                writable_loads += 1  # memsz > filesz would be zero-filled .bss
    check("one LOAD segment, not writable, no zero-filled tail", loads == 1 and writable_loads == 0, f"LOAD segments {loads}, writable or extended {writable_loads}")

    # decode .text
    text = next(s for s in secs if s["nm"] == ".text")
    t = b[text["off"]:text["off"] + text["size"]]
    i = 0
    syscalls = {}
    internal = 0
    indirect = 0
    unknown = []
    lddw = 0
    exits = 0
    while i < len(t):
        op = t[i]
        src = t[i + 1] >> 4
        if op == 0x18:  # lddw: two slots
            lddw += 1
            i += 16
            continue
        if op == 0x85:
            imm = struct.unpack_from("<I", t, i + 4)[0]
            if src == 0:
                nm = HASH_TO_NAME.get(imm)
                if nm is None:
                    unknown.append((i, imm))
                    nm = f"unknown_0x{imm:08x}"
                syscalls.setdefault(nm, []).append(i)
            else:
                internal += 1
        elif op == 0x8d:
            indirect += 1
        elif op == 0x95:
            exits += 1
        i += 8
    print("calls in .text:")
    print(f"  lddw instructions skipped (16 bytes): {lddw}")
    print(f"  internal calls (src=1): {internal}")
    print(f"  indirect calls (callx): {indirect}")
    print(f"  exit instructions: {exits}")
    total = sum(len(v) for v in syscalls.values())
    print(f"  syscall call sites: {total}, distinct syscalls: {len(syscalls)}")
    for nm in sorted(syscalls):
        sites = ", ".join(f".text+0x{x:x}" for x in syscalls[nm])
        print(f"    {nm:<24} hash 0x{murmur3_32(nm.encode()) if not nm.startswith('unknown') else 0:08x}  sites: {sites}")
    check("every syscall hash resolves to a known Solana syscall", not unknown, f"{unknown or 'all resolved'}")
    check("no indirect calls (callx)", indirect == 0)
    check("no heap allocator syscall (sol_alloc_free_)", "sol_alloc_free_" not in syscalls)
    print("OK: binary audit passed" if ok else "FAILED: binary audit")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
