import sys, pathlib, json, subprocess, concurrent.futures

REPO = pathlib.Path(__file__).resolve().parent.parent
CHECKER = REPO / "scripts" / "check_module.py"
PY = sys.executable

def check_one(m: int):
    f = REPO / "Iter136Audited" / f"M{m:03d}.lean"
    a = REPO / "audit" / f"M{m:03d}.json"
    if not f.exists():
        return {"module": m, "rc": 1, "res": {"status": "MISSING"}, "aud": {}, "hygiene": []}
    p = subprocess.run([PY, str(CHECKER), str(f)], capture_output=True, text=True, timeout=240)
    raw = f.read_text("utf-8")
    import re as _re
    hygiene = [
        lbl for pat, lbl in [
            (r"[A-Za-z]:\\Users\\", "local_user_path"),
            (r"\b[A-Z]:\\Erdos", "local_drive_path"),
            (r"0thernes\s+L" + r"LC", "unformed_entity"),
        ]
        if _re.search(pat, raw, _re.I)
    ]
    aud = {}
    if a.exists():
        try:
            aud = json.loads(a.read_text("utf-8"))
        except Exception as e:
            aud = {"parse_error": str(e)}
    res = {}
    if p.returncode == 0:
        res = json.loads(p.stdout.strip().splitlines()[-1])
    else:
        res = {"status": "FAIL", "err": (p.stdout + "\n" + p.stderr)[:300]}
    return {"module": m, "rc": p.returncode, "res": res, "aud": aud, "hygiene": hygiene}

def main():
    start = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    end = int(sys.argv[2]) if len(sys.argv) > 2 else 131
    mods = list(range(start, end + 1))
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        rows = list(ex.map(check_one, mods))

    ok = [r for r in rows if r["rc"] == 0]
    bad = [r for r in rows if r["rc"] != 0]
    hyg = [r for r in rows if r["hygiene"]]
    tot_thms = sum(r["res"].get("public_theorems", 0) for r in ok)
    tot_lines = sum(r["res"].get("lines", 0) for r in ok)
    tot_warn = sum(r["res"].get("warnings", 0) for r in ok)
    print(f"INDEPENDENT VERIFY M{start:03d}-M{end:03d}: {len(ok)}/{len(mods)} PASS | FAIL: {[r['module'] for r in bad]} | thms={tot_thms} | lines={tot_lines} | warnings={tot_warn} | hygiene_issues={len(hyg)}")
    for r in bad:
        print(f"  FAIL M{r['module']:03d}: {r['res'].get('err','')[:200]}")
    for r in hyg:
        print(f"  HYGIENE M{r['module']:03d}: {r['hygiene']}")
    print("Defects discovered and documented:")
    for r in rows:
        df = r["aud"].get("defects_found") or []
        if df:
            v = r["aud"].get("audit_verdict", "?")
            print(f"  M{r['module']:03d} [{v}]: {df}")
    sys.exit(0 if not bad and not hyg else 1)

if __name__ == "__main__":
    main()
