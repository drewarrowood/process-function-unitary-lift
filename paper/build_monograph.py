#!/usr/bin/env python3
"""Build paper/monograph.pdf from paper/monograph.tex."""
from __future__ import annotations
import shutil, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
PAPER = ROOT / "paper"

def main():
    with tempfile.TemporaryDirectory(prefix="mono-pdf-") as tmp:
        work = Path(tmp)
        shutil.copy(PAPER / "monograph.tex", work / "monograph.tex")
        shutil.copy(PAPER / "monograph.bib", work / "monograph.bib")
        shutil.copytree(PAPER / "monograph", work / "monograph")
        for _ in range(2):
            subprocess.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "monograph.tex"],
                cwd=work, check=True,
            )
        subprocess.run(["bibtex", "monograph"], cwd=work, check=True)
        for _ in range(3):
            subprocess.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "monograph.tex"],
                cwd=work, check=True,
            )
        shutil.copy(work / "monograph.pdf", PAPER / "monograph.pdf")
    print("wrote", PAPER / "monograph.pdf")

if __name__ == "__main__":
    main()
