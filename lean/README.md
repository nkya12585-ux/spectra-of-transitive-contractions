# Lean sources for Spectra of Transitive Contractions

The core prescribed-spectrum construction is fully formalized. Three classical results enter the full classification and applications through explicit proof parameters. See [CITATIONS.md](SpectraTransitive/CITATIONS.md) for the exact references and scope.

## Reproduce the checks

Use the pinned Lean 4.36.0 toolchain, then run from this directory

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` prints complete result types, the three interface structures, axiom dependencies of 13 declarations, and direct dependencies of selected construction steps. It also checks that zero is outside the essential spectrum of the identity.

The independent source rebuild completed with 6368 Lake jobs. The core construction, accretive semigroup result, and two-sided transitive half-annulus construction have no external literature interface parameters. The full equivalence takes Riesz and BCP proofs, the Halmos counterexample takes a Foiaş–Pearcy transfer proof, and the higher-power half-annulus conclusion takes a BCP proof. Only the standard foundational axioms appeared in the audited declarations. The classical interface proofs remain explicit inputs.

The Fredholm essential spectrum uses Mathlib's `ContinuousLinearMap.IsFredholm`. The source uses the original dependency lock file and public Mathlib revision, so it can be built independently of local Windows paths.
