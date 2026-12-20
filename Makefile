# Kepler Conjecture in Lean 4 (v4.37.0) — Makefile
#
# `defaultTargets = ["KeplerSpec"]` covers the full 1,303-module proof closure
# including `Kepler.Final` (`KeplerAcceptance`, 1,302 modules) and `Kepler.Spec`.
# Never invoke `lake build Kepler` (the wildcard library glob is reserved for
# single-module membership only). On <= 36 GB RAM machines, cap Lake's thread pool
# via `LEAN_NUM_THREADS=6` (or use `scripts/verify.py --max-jobs 5 --max-ram-gb 24`).

.PHONY: build check acceptance-check check-codegen check-antipatterns verify-manifests materialize cache

export PATH := $(HOME)/.elan/bin:$(PATH)
LEAN_NUM_THREADS ?= 6

# Standard build (`defaultTargets = ["KeplerSpec"]`, covers `Kepler.Final` / `KeplerAcceptance`)
build:
	cd lean && LEAN_NUM_THREADS=$(LEAN_NUM_THREADS) lake build

# Standard-Three `#print axioms` audit (`Kepler.Final` / `Kepler.Spec`)
check:
	cd lean && lake env lean scripts/AxiomAudit.lean

# Static governance, closure, and trust-hygiene gates (zero Lean)
acceptance-check:
	python3 scripts/check_acceptance_targets.py
	python3 scripts/check_codegen.py
	python3 scripts/check_antipatterns.py

check-codegen:
	python3 scripts/check_codegen.py

check-antipatterns:
	python3 scripts/check_antipatterns.py

# Developer/maintainer: verify existing generated certificate files against SHA-256 manifests (< 0.2s)
verify-manifests:
	python3 scripts/materialize_certs.py --all --verify-only

# Developer/maintainer: regenerate all active certificate families and verify SHA-256 manifests
# (NOT required for ordinary `make build` — active certificates are tracked directly in git per 2026-12-20 decision)
materialize:
	python3 scripts/materialize_certs.py --all --verify

cache:
	cd lean && lake exe cache get
