import sys, re, pathlib, subprocess, tempfile, json, shutil

LEAN = shutil.which('lean') or 'lean'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def strip_comments(code: str) -> str:
    # Remove block comments /- ... -/ (non-nested approximation + line comments)
    s = re.sub(r'/-.*?-/', '', code, flags=re.S)
    s = re.sub(r'--[^\n]*', '', s)
    return s

def check_file(path_str: str):
    p = pathlib.Path(path_str)
    if not p.exists():
        print(f"FAIL: file does not exist: {p}")
        sys.exit(1)
    raw = p.read_text('utf-8')
    clean = strip_comments(raw)

    # 1. Forbidden tokens / imports / trust leaks
    forbidden = [
        (r'\bsorry\b', 'sorry'),
        (r'\badmit\b', 'admit'),
        (r'\bnative_decide\b', 'native_decide'),
        (r'(?m)^\s*axiom\b', 'custom axiom'),
        (r'(?m)^\s*unsafe\b', 'unsafe'),
        (r'(?m)^\s*partial\b', 'partial'),
        (r'(?m)^\s*opaque\b', 'opaque'),
        (r'@\[extern\b', '@[extern]'),
        (r'@\[implemented_by\b', '@[implemented_by]'),
        (r'(?m)^\s*import\s+Mathlib', 'Mathlib import'),
        (r'(?m)^\s*import\s+', 'external import (must be standalone zero-import)'),
    ]
    bad = []
    for pat, label in forbidden:
        if re.search(pat, clean):
            bad.append(label)
    if bad:
        print(f"FAIL: forbidden constructs found in {p.name}: {bad}")
        sys.exit(1)

    if 'set_option autoImplicit false' not in clean:
        print(f"FAIL: missing `set_option autoImplicit false` in {p.name}")
        sys.exit(1)

    # 2. Extract all top-level and namespaced theorem names by tracking namespace stack
    ns_stack = []
    thms = []
    for line in clean.splitlines():
        m_ns = re.match(r'^\s*namespace\s+([A-Za-z0-9_.]+)\s*$', line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r'^\s*end\s+([A-Za-z0-9_.]+)\s*$', line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_th = re.match(r'^\s*(?:private\s+)?(theorem|lemma)\s+([A-Za-z0-9_\']+)', line)
        if m_th and not line.lstrip().startswith('private '):
            full = '.'.join(ns_stack + [m_th.group(2)]) if ns_stack else m_th.group(2)
            thms.append(full)

    if not thms:
        print(f"FAIL: no public theorems found in {p.name}")
        sys.exit(1)

    # 3. Compile original file + axiom audit in a temp copy
    # Strip any trailing #print axioms to avoid duplicates, then append #print axioms for ALL public theorems
    body = re.sub(r'(?m)^#print axioms [^\n]*$', '', raw)
    audit_src = body + '\n\n' + '\n'.join(f'#print axioms {t}' for t in thms) + '\n'
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, encoding='utf-8', newline='\n') as tf:
        tf.write(audit_src)
        tmp_path = tf.name

    try:
        proc = subprocess.run(
            [LEAN, '-j1', '-M2048', '-DElab.async=false', '-DmaxErrors=30', tmp_path],
            capture_output=True, text=True, timeout=180
        )
    except subprocess.TimeoutExpired:
        pathlib.Path(tmp_path).unlink(missing_ok=True)
        print(f"FAIL: Lean compiler timed out (>180s) on {p.name}")
        sys.exit(1)
    finally:
        pathlib.Path(tmp_path).unlink(missing_ok=True)

    out = proc.stdout + '\n' + proc.stderr
    if proc.returncode != 0:
        print(f"FAIL: Lean exited with code {proc.returncode} on {p.name}")
        print(out[:4000])
        sys.exit(1)

    # 4. Parse axioms from output
    axioms_used = set()
    bad_axioms = []
    audited_count = 0
    for line in out.splitlines():
        m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        m2 = re.match(r"^'([^']+)' does not depend on any axioms", line)
        if m1:
            audited_count += 1
            axs = [a.strip() for a in m1.group(2).split(',') if a.strip()]
            for a in axs:
                axioms_used.add(a)
                if a not in ALLOWED_AXIOMS:
                    bad_axioms.append((m1.group(1), a))
        elif m2:
            audited_count += 1

    if bad_axioms:
        print(f"FAIL: forbidden axioms in {p.name}: {bad_axioms[:10]}")
        sys.exit(1)

    # Also check clean compile of the actual file itself (without temp edits)
    proc2 = subprocess.run(
        [LEAN, '-j1', '-M2048', '-DElab.async=false', str(p)],
        capture_output=True, text=True, timeout=180
    )
    if proc2.returncode != 0:
        print(f"FAIL: direct compile failed on {p.name}")
        print((proc2.stdout + '\n' + proc2.stderr)[:3000])
        sys.exit(1)

    result = {
        'file': p.name,
        'status': 'PASS',
        'lines': raw.count('\n'),
        'public_theorems': len(thms),
        'axioms_audited': audited_count,
        'axioms_used': sorted(axioms_used),
        'warnings': len([l for l in (proc2.stdout + proc2.stderr).splitlines() if ': warning:' in l])
    }
    print(json.dumps(result))

if __name__ == '__main__':
    check_file(sys.argv[1])
