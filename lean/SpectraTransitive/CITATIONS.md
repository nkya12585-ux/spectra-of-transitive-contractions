# Sources and scope of the classical literature interfaces

The interfaces in `ExternalTheorems.lean` are propositions passed explicitly to subsequent theorems. The project formalizes the deductions from these inputs. A proof of each interface must be supplied to obtain the corresponding fully instantiated theorem.

The applications in this project use separable infinite-dimensional complex Hilbert spaces. The interface structures themselves are currently parameterized by a general complete complex Hilbert space. The source comparisons below establish the interfaces for the space assumptions used in the applications. Generality beyond the cited literature requires a separate justification.

## Brown–Chevreau–Pearcy

S. W. Brown, B. Chevreau, and C. Pearcy, *On the structure of contraction operators. II*, Journal of Functional Analysis 76 (1988), 30–55, Corollary 1.2, printed page 31.

The corollary states that a contraction whose spectrum contains the entire unit circle has a nontrivial invariant subspace. This is encoded by `BCPTheorem.not_transitive`. It supplies the unit-circle exclusion in the necessary direction of Theorem 1.1 and the invariant-subspace conclusion for higher powers in Proposition 8.3.

[Original article](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/27446/0000486.pdf)

## Riesz spectral connectedness

T. Bühler and D. A. Salamon, *Functional Analysis*, Graduate Studies in Mathematics 191, American Mathematical Society, 2018, Theorem 5.25(vi), holomorphic functional calculus. The authors' publicly available 8 June 2017 notes contain the same numbered theorem, printed page 228.

`RieszConnectedness.isConnected_spectrum` records a consequence of that spectral decomposition theorem. A disconnected compact spectrum splits into two disjoint nonempty compact parts. The associated spectral projection gives closed invariant summands with those spectra. Both summands are nonzero, which contradicts transitivity. Nonemptiness of the spectrum is supplied by the complex Banach-space spectral theorem. The interface explicitly requires a nontrivial space.

[Authors' notes](https://people.math.ethz.ch/~salamon/PREPRINTS/funcana.pdf)

## Foiaş–Pearcy transfer

C. Foiaş and C. M. Pearcy, *(BCP)-operators and enrichment of invariant subspace lattices*, Journal of Operator Theory 9 (1983), 187–202, Theorem 5.1 and Corollary 5.3 with its proof, printed pages 198–200. Theorem 2.1 supplies the conformal map used by Theorem 5.1. The paper fixes a separable infinite-dimensional complex Hilbert space on page 187.

The input A is a completely nonunitary contraction with connected spectrum containing 1, namely class (P) in the paper. Set B = (k ∘ g)(A) from Theorem 5.1 and T = B⁻¹. Theorem 5.1(1) gives an invertible contraction T, and Theorem 5.1(3) gives Lat(T⁻¹) = Lat(A). Corollary 5.3 and its proof give a closed T-invariant subspace outside Lat(A). These are exactly the conclusions packaged by `FoiasPearcyTransfer.transfer`.

`cor_halmos_from_interval` checks the class-(P) conditions for the interval-spectrum transitive contraction and then uses this interface. The direction of the inverse is essential to this deduction.

[Original article](https://jot.theta.ro/jot/archive/1983-009-001/1983-009-001-010.pdf)

## Reading the kernel audit

`#print axioms` lists global axiom dependencies of a declaration. Explicit proof parameters remain in the declaration's type. Consequently, both `#check @SpectraTransitive.cor_halmos` and `#print axioms SpectraTransitive.cor_halmos` are included in the audit. The parameter `FoiasPearcyTransfer H` must still be provided even when the axiom list contains only Lean's standard foundational axioms.
