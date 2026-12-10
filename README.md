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

## Proof and formalization status

The proofs are presented in the manuscript. The [preliminary Lean 4 development](lean/) was used to check selected auxiliary arguments and the dependence of several statements on their hypotheses. In that development the prescribed-spectrum construction and the Foiaş–Pearcy transfer are assumed as axioms, and the Fredholm essential spectrum has a placeholder definition. The manuscript includes the disclosure of generative AI use and the scope of the Lean work.

The Lean files are organized as a Lake project. From `lean/`, run `lake update`, `lake build`, and `lake env lean TransitiveContractions/MainAudit.lean` to display the axiom dependencies. The project pins Lean and Mathlib.
