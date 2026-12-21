# Technical Paper Draft: A Single-Kernel Lean 4 Formalization of the Kepler Conjecture

This directory contains the standalone arXiv-ready LaTeX source for the technical paper describing `lispc/kepler-lean4` (`v2.4.0`, verified under `leanprover/lean4:v4.37.0` and `mathlib@v4.37.0`).

## Contents

- `main.tex`: Complete LaTeX manuscript (`article` class, standard arXiv packages only).
- `references.bib`: BibTeX bibliography covering Hales (2005, 2012, 2017, 2024), Flyspeck-Tame, Lean 4 / Mathlib, and `kepler-lean4` (`v2.4.0`).
- `Makefile`: Standard `pdflatex` + `bibtex` build script (`make all`, `make clean`, `make dist`).
- `kepler_lean4.pdf`: Pre-compiled PDF matching `main.tex` (`v2.4.0`).

## Building

```sh
make
```
