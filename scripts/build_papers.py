#!/usr/bin/env python3
"""Typeset both preprints with XeLaTeX. No network or shell escape is needed."""
# Copyright (c) 2026 LVfa. SPDX-License-Identifier: MIT
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "paper",
                        help="directory for the two finished PDFs")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    engine = shutil.which("xelatex")
    if engine is None:
        parser.error("XeLaTeX is required on PATH")
    env = os.environ.copy()
    env.setdefault("SOURCE_DATE_EPOCH", "1795824000")
    env["FORCE_SOURCE_DATE"] = "1"
    with tempfile.TemporaryDirectory(prefix="c7-typeset-") as tmp:
        for tex in (ROOT / "paper").glob("*.tex"):
            shutil.copyfile(tex, Path(tmp) / tex.name)
        for language in ("en", "zh"):
            stem = f"c7-capacity-{language}"
            for _ in range(2):
                subprocess.run([engine, "-no-shell-escape", "-interaction=batchmode",
                                "-halt-on-error", "-file-line-error", stem + ".tex"],
                               cwd=tmp, env=env, check=True)
            log = (Path(tmp) / (stem + ".log")).read_text(errors="replace")
            if "Missing character:" in log or "undefined references" in log:
                raise ValueError(f"Unresolved glyphs or references in {stem}")
            shutil.copyfile(Path(tmp) / (stem + ".pdf"), args.output / (stem + ".pdf"))
            print(stem + ".pdf")


if __name__ == "__main__":
    main()
