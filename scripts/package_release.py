#!/usr/bin/env python3
"""
Package frozen PDF, clean-room arXiv source tarball, and deterministic CHECKSUMS.sha256
for erdos-142-iter136-audited-lean4.
"""
from __future__ import annotations

import hashlib
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
BUILD_DIR = PAPER_DIR / "build"
DIST_DIR = ROOT / "dist"
PDF_NAME = "Donahue_2026_erdos142_iter136_audited_lean4.pdf"
TAR_NAME = "arxiv_submission.tar.gz"
TECTONIC = Path(shutil.which("tectonic") or (Path.home() / ".local" / "bin" / "tectonic.exe"))

EXCLUDE_DIRS = {".git", ".lake", "build", "__pycache__", ".pytest_cache"}
EXCLUDE_FILES = {"CHECKSUMS.sha256"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def build_arxiv_tarball(dest: Path) -> None:
    files = [
        (PAPER_DIR / "main.tex", "main.tex"),
        (PAPER_DIR / "references.bib", "references.bib"),
        (BUILD_DIR / "main.bbl", "main.bbl"),
    ]
    for src, _ in files:
        if not src.exists():
            raise FileNotFoundError(f"Missing required paper source: {src}")
    with tarfile.open(dest, "w:gz", format=tarfile.GNU_FORMAT) as tf:
        for src, arcname in files:
            info = tf.gettarinfo(str(src), arcname=arcname)
            info.uid = 0
            info.gid = 0
            info.uname = ""
            info.gname = ""
            info.mtime = 1797811200  # 2026-12-21T00:00:00Z deterministic
            with src.open("rb") as f:
                tf.addfile(info, f)


def test_arxiv_tarball(tar_path: Path) -> None:
    if not TECTONIC.exists():
        print("Skipping clean-room tectonic test (tectonic not at default path)")
        return
    with tempfile.TemporaryDirectory(prefix="arxiv_test_") as td:
        tdir = Path(td)
        with tarfile.open(tar_path, "r:gz") as tf:
            tf.extractall(tdir, filter="data")
        out_dir = tdir / "out"
        out_dir.mkdir(parents=True, exist_ok=True)
        res = subprocess.run(
            [str(TECTONIC), "-X", "compile", "main.tex", "--outdir", str(out_dir)],
            cwd=tdir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if res.returncode != 0 or not (tdir / "out" / "main.pdf").exists():
            raise RuntimeError(f"Clean-room arXiv tarball compile failed:\n{res.stdout}\n{res.stderr}")
    print("[PASS] Clean-room arXiv tarball unpacked and compiled with exit 0.")


def write_checksums() -> int:
    entries: list[tuple[str, str]] = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT)
        if any(part in EXCLUDE_DIRS for part in rel.parts):
            continue
        if rel.as_posix() in EXCLUDE_FILES:
            continue
        if rel.parts[0] == "paper" and len(rel.parts) > 1 and rel.parts[1] == "build":
            continue
        entries.append((sha256_file(p), rel.as_posix()))

    lines = [f"{digest}  {path}" for digest, path in sorted(entries, key=lambda x: x[1])]
    (ROOT / "CHECKSUMS.sha256").write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
    return len(entries)


def verify_checksums() -> int:
    manifest = ROOT / "CHECKSUMS.sha256"
    count = 0
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        actual = sha256_file(ROOT / rel)
        if actual != expected:
            raise RuntimeError(f"Checksum mismatch for {rel}: {actual} != {expected}")
        count += 1
    return count


def main() -> None:
    DIST_DIR.mkdir(parents=True, exist_ok=True)
    pdf_src = BUILD_DIR / "main.pdf"
    if not pdf_src.exists():
        raise FileNotFoundError(f"Compiled PDF missing: {pdf_src}")
    pdf_dst = DIST_DIR / PDF_NAME
    shutil.copy2(pdf_src, pdf_dst)
    print(f"Copied frozen PDF -> {pdf_dst.relative_to(ROOT)} ({pdf_dst.stat().st_size} bytes, SHA-256: {sha256_file(pdf_dst)})")

    tar_dst = DIST_DIR / TAR_NAME
    build_arxiv_tarball(tar_dst)
    print(f"Built arXiv tarball -> {tar_dst.relative_to(ROOT)} ({tar_dst.stat().st_size} bytes, SHA-256: {sha256_file(tar_dst)})")
    test_arxiv_tarball(tar_dst)

    n = write_checksums()
    v = verify_checksums()
    assert n == v
    print(f"[PASS] Wrote and verified CHECKSUMS.sha256 ({v} files).")


if __name__ == "__main__":
    main()
