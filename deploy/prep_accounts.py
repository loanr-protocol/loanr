#!/usr/bin/env python3
"""Make the account files for the local lending test from real mainnet dumps.

  python3 -I deploy/prep_accounts.py <dumpDir> <outDir> <programId> <mintAuthPubkey> <mintAuthKeyFile> <addr...>

dumpDir holds `solana account <addr> --output json` dumps of the USDC mint and the Pyth SOL/USD and
USDC/USD price accounts (7UVim..., Dpw1...). Writes to outDir:
  usdc-mint.json     the real USDC mint with its mint authority swapped for a local test key
  fresh-sol.json, fresh-usdc.json, stale-sol.json, crash-sol.json
                     copies of the real Pyth accounts (same owner, feed id, verification, price
                     and confidence) at new addresses, with the publish time moved and, for
                     crash-sol, the SOL price cut by 40%
  accounts.json      the addresses and numbers the test needs
The extra addresses (fresh SOL, fresh USDC, stale SOL, crash SOL) come in as the last 4 args.
"""
import base64, json, struct, sys, time, os

dump, out, program_id, mint_auth, mint_auth_key = sys.argv[1:6]
fresh_sol_a, fresh_usdc_a, stale_sol_a, crash_sol_a = sys.argv[6:10]
SOL_FEED_ACC, USDC_FEED_ACC = "7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE", "Dpw1EAVrSB1ibxiDQyTAW6Zip3J4Btk2x4SgApQCeFbX"
USDC = "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"
RECEIVER = "rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ"
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58decode(s):
    n = 0
    for ch in s:
        n = n * 58 + B58.index(ch)
    b = n.to_bytes(32, "big")
    return b


def load(addr):
    j = json.load(open(os.path.join(dump, addr + ".json")))
    return j, bytearray(base64.b64decode(j["account"]["data"][0]))


def save(name, addr, j, data):
    j = json.loads(json.dumps(j))
    j["pubkey"] = addr
    j["account"]["data"] = [base64.b64encode(bytes(data)).decode(), "base64"]
    json.dump(j, open(os.path.join(out, name), "w"))


now = int(time.time())
fresh_t = now + 45          # valid on chain from now-15 s to now+105 s
# USDC mint: COption tag (u32 = 1) + 32-byte mint authority at the start
j, d = load(USDC)
assert len(d) == 82 and d[44] == 6
d[0:4] = struct.pack("<I", 1)
d[4:36] = b58decode(mint_auth)
save("usdc-mint.json", USDC, j, d)

info = {"programId": program_id, "usdcMintAuthorityKey": mint_auth_key, "realSol": SOL_FEED_ACC, "realUsdc": USDC_FEED_ACC,
        "freshSol": fresh_sol_a, "freshUsdc": fresh_usdc_a, "staleSol": stale_sol_a, "crashSol": crash_sol_a, "freshPublish": fresh_t}
for acc, key in ((SOL_FEED_ACC, "sol"), (USDC_FEED_ACC, "usdc")):
    j, d = load(acc)
    assert j["account"]["owner"] == RECEIVER and len(d) == 134 and d[40] == 1, "unexpected Pyth account " + acc
    assert struct.unpack_from("<i", d, 89)[0] == -8
    price, conf = struct.unpack_from("<qQ", d, 73)
    pub = struct.unpack_from("<q", d, 93)[0]
    info[key + "Price"], info[key + "Conf"], info["real" + key.capitalize() + "Publish"] = price, conf, pub
    f = bytearray(d)
    struct.pack_into("<qq", f, 93, fresh_t, fresh_t)          # publish_time, prev_publish_time
    save("fresh-%s.json" % key, fresh_sol_a if key == "sol" else fresh_usdc_a, j, f)
    if key == "sol":
        s = bytearray(d)
        struct.pack_into("<qq", s, 93, now - 3600, now - 3600)
        save("stale-sol.json", stale_sol_a, j, s)
        c = bytearray(f)
        crash = price * 60 // 100
        struct.pack_into("<q", c, 73, crash)
        struct.pack_into("<Q", c, 81, conf * 60 // 100)
        save("crash-sol.json", crash_sol_a, j, c)
        info["crashPrice"] = crash
json.dump(info, open(os.path.join(out, "accounts.json"), "w"), indent=2)
print(json.dumps(info))
