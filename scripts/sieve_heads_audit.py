"""Read-only audit of local direct-compiler logs, outputs and proposal counts.

Run from the repository root. This does not invoke Lean or replace a replay.
"""
import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re

from sieve_heads_all import stride
from sieve_heads_low import GROUPS

OUT = Path("build/JSP300")
LOG = Path("logs")
SRC = Path("JSP300")
AXIOMS = "depends on axioms: [propext, Classical.choice, Quot.sound]"


def require(condition, label):
    if not condition:
        raise SystemExit("Audit failed for " + str(label))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def audit_log(module, *theorems):
    path = LOG / ("s" + module[1:] + ".log")
    text = path.read_text()
    require((OUT / (module + ".olean")).stat().st_size > 0, module)
    require(not re.search(r"warning:|error:|sorryAx|native_decide", text), path)
    for name in theorems:
        require(f"'Erdos364.Sieve.{name}' {AXIOMS}" in text, name)
    return path.with_suffix(".json")


def audit_square():
    plan = json.loads((LOG / "sieveSquarePlan.json").read_text())
    require(len(plan["modules"]) == 21 and plan["threshold"] == 2816, "square plan")
    tool = json.loads((LOG / "sieveSquareChunk00.json").read_text())["tool"]
    chain = sha256(tool.encode())
    for dep in ("SieveSquareBlocks", "SieveSquareFilter"):
        chain.update((OUT / (dep + ".olean")).read_bytes())
    for index, entry in enumerate(plan["modules"]):
        module = f"SieveSquareChunk{index:02}"
        names = {8: ["head"], 20: ["tail", "squares"]}.get(index, [])
        path = audit_log(module, *["Square.Complete." + s for s in names])
        record = json.loads(path.read_text())
        src = (SRC / (module + ".lean")).read_bytes()
        chain.update(src)
        require(entry["name"] == module and sha256(src).hexdigest() == entry["sha256"], module)
        require(record["tool"] == tool and record["exit"] == 0, path)
        require(record["key"] == chain.hexdigest(), path)
        obj = digest(OUT / (module + ".olean"))
        require(record["olean_sha256"] == obj, module)
        chain.update(obj.encode())
    print("Square modules checked", len(plan["modules"]))
    return tool


def audit_head(module, tool, recorded):
    path = audit_log(module, f"Approx.Band.{module[5:]}.checked")
    src = SRC / (module + ".lean")
    text = src.read_text()
    if recorded or path.exists():
        record = json.loads(path.read_text())
        deps = re.findall(r"^import JSP300\.(\w+)$", text, re.M)
        key = dict(source=digest(src), tool=tool, threads=1,
                   dependencies={d: digest(OUT / (d + ".olean")) for d in deps})
        require(record["key"] == key and record["exit"] == 0, path)
        require(record["object"] == digest(OUT / (module + ".olean")), module)
    return text


def count_rows(text, lo, hi):
    entries = re.findall(r"^theorem checked\d+ : GenericHead (\d+) (\d+) :=", text, re.M)
    bs = [b for b in range(lo, hi) if all(b % (i*i) for i in range(2, isqrt(b)+1))]
    require(bs == [int(b) for b, _ in entries], (lo, hi))
    rows = 0
    for b, cap in entries:
        b, cap = int(b), int(cap)
        exponent = 108 - b % 2 - 10 * (b % 3 == 0)
        height = (2**exponent-1)//b**3+1
        require(cap % 24 == 0 and (cap-24)**5 < height <= cap**5, (b, cap))
        step = (4 if b % 2 else 8) * (3 if b % 3 == 0 else 1)
        rows += cap // step
    return len(bs), rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--upper-stop", type=int, default=4096)
    ap.add_argument("--skip-low", action="store_true")
    args = ap.parse_args()
    if args.upper_stop not in [*range(300, 4001, 100), 4096]:
        ap.error("Choose a completed upper-group endpoint")
    tool = audit_square()
    audit_head("SieveHead257", tool, False)
    early = audit_head("SieveHeads258", tool, False)
    n, rows = count_rows(early, 258, 270)
    total_b, total_rows = n + 1, rows + 32768
    print("257 270", total_b, total_rows)
    groups = [(270, 300, 10)]
    groups += [(lo, min(lo+100, 4096), stride(lo)) for lo in range(300, args.upper_stop, 100)]
    if not args.skip_low:
        groups.extend(GROUPS)
    for lo, hi, spacing in groups:
        starts = list(range(lo, hi, spacing))
        module = f"SieveHeads{lo}"
        text = audit_head(module, tool, lo != 270)
        require(re.findall(r"^import JSP300\.SieveHeads(\d+)Part$", text, re.M)
                == [str(a) for a in starts], module)
        group_b, group_rows = 0, 0
        for a in starts:
            text = audit_head(f"SieveHeads{a}Part", tool, lo != 270)
            n, rows = count_rows(text, a, min(a+spacing, hi))
            group_b += n
            group_rows += rows
        print(lo, hi, group_b, group_rows)
        total_b += group_b
        total_rows += group_rows
    print("Audited squarefree b", total_b, "progression rows", total_rows)


if __name__ == "__main__":
    main()
