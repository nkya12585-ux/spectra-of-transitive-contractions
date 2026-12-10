# Spectra of Transitive Contractions and Halmos's Third Problem

[Read the preprint (PDF)](Spectra_of_Transitive_Contractions.pdf) · [LaTeX source](Spectra_of_Transitive_Contractions.tex) · [Lean 4 source](lean/)

A bounded operator on a complex Hilbert space is *transitive* if its only closed invariant subspaces are the zero subspace and the whole space. This preprint determines exactly which sets occur as the spectra of transitive contractions on a separable infinite-dimensional complex Hilbert space.

## Main result

A set $K\subseteq\mathbb C$ is the spectrum of a transitive contraction if and only if it is nonempty, compact, connected, contained in the closed unit disc, and omits at least one point of the unit circle. Every such $K$ has a realization with Fredholm essential spectrum $K$ for which both the powers of the operator and the powers of its adjoint converge strongly to zero.

The construction adapts the finite-block coupling of Claude (Anthropic). Marked normal comparison blocks and polynomial interpolation allow the spectrum to be prescribed while retaining the polynomial separation estimates used to prove transitivity.

The case $K=[0,1]$, combined with the Foiaş–Pearcy functional calculus, produces an invertible contraction with a nontrivial closed invariant subspace and a transitive inverse. This gives an independent route to a negative answer to Halmos's third problem, following [Yongxi Lin's earlier public counterexample and Lean development](https://github.com/CoolRmal/transitive-operators). We thank Lin for making that work available. The paper also gives applications to contractive semigroups and to higher powers of operators with half-annular spectrum.

## Build the manuscript

With a standard LaTeX installation, run the following commands from the repository root. The bibliography is included in the source.

```sh
pdflatex Spectra_of_Transitive_Contractions.tex
pdflatex Spectra_of_Transitive_Contractions.tex
```

## Lean formalization and verification scope

The core prescribed-spectrum construction is fully formalized in Lean 4. On every separable infinite-dimensional complex Hilbert space, `exists_transitive_C00_contraction_with_spectrum` constructs a transitive contraction of class C₀₀ with spectrum and Fredholm essential spectrum equal to each admissible set K. This theorem has no external literature interface parameters. The accretive semigroup conclusion and the half-annulus construction with transitive operator and inverse are also formalized without those parameters.

Three classical literature results are supplied through explicit proof parameters in `ExternalTheorems.lean`.

| Result | Explicit literature inputs |
|---|---|
| Full equivalence in Theorem 1.1 (`thm_main`) | `RieszConnectedness H`, `BCPTheorem H` |
| Halmos counterexample (`cor_halmos`) | `FoiasPearcyTransfer H` |
| Higher-power conclusion for the half-annulus (`prop_annulus`) | `BCPTheorem H` |

The project proves these implications given the interface proofs. Formal proofs of the three classical inputs remain to be supplied. Their sources, applicable space assumptions, and the derivation of each interface are documented in [the literature interface notes](lean/SpectraTransitive/CITATIONS.md).

An independent rebuild on 10 December 2026 completed successfully (6368 Lake jobs). All 19 project source files matched the supplied bundle by SHA-256, and all nine dependency revisions matched its lock file. A fresh audit of 13 core and supporting declarations reported only `propext`, `Classical.choice`, and `Quot.sound`. Read the complete theorem types alongside the axiom report, since the literature inputs appear as theorem parameters. A regression check confirms that zero lies outside the Fredholm essential spectrum of the identity operator.

From `lean/`, with Lean 4.36.0 installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Lean and Mathlib revisions are pinned in `lean-toolchain` and `lake-manifest.json`. The manuscript contains the declaration of generative AI use.
