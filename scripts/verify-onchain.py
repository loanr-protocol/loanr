#!/usr/bin/env python3
"""Hash the live loanr program bytes on mainnet and compare with the published sha256."""
import json, urllib.request, base64, hashlib, sys
RPC = sys.argv[1] if len(sys.argv) > 1 else "https://api.mainnet-beta.solana.com"
PID = "3r1UhB9X1UptGmX7vbVLw4MovTGEixGwfT8aqSqxuRbo"
EXPECTED = "e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249"
SIZE = 29144
def call(m, p):
    r = urllib.request.Request(RPC, data=json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p}).encode(), headers={"Content-Type": "application/json"})
    return json.load(urllib.request.urlopen(r, timeout=30))["result"]["value"]
pd = call("getAccountInfo", [PID, {"encoding": "jsonParsed"}])["data"]["parsed"]["info"]["programData"]
info = call("getAccountInfo", [pd, {"encoding": "jsonParsed"}])["data"]["parsed"]["info"]
d = base64.b64decode(call("getAccountInfo", [pd, {"encoding": "base64"}])["data"][0])
h = hashlib.sha256(d[45:45 + SIZE]).hexdigest()
pad = all(b == 0 for b in d[45 + SIZE:])
print(json.dumps({"programId": PID, "sha256": h, "verified": h == EXPECTED and pad, "upgradeAuthority": info.get("authority"), "immutable": info.get("authority") is None}, indent=2))
sys.exit(0 if h == EXPECTED and pad else 1)
