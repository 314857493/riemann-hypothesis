module

import TauCeti.RingTheory.DiscreteValuationRing.KernelLength
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
public import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# Maximal minors and lengths

Let `A` be a matrix over a discrete valuation ring `O` and let `a ≠ 0`. The length of the kernel of
`A` on `(O / a) ^ k` is the least valuation of a maximal minor of the matrix formed by the rows of
`A` and of `a • 1`. Each selected matrix kills the kernel modulo `a`, so its determinant valuation
bounds the kernel length. Conversely, the lattice bound supplies a square matrix with rows in this
span and determinant valuation at most the kernel length. A minor of least valuation divides that
determinant.

* `New.Selmer.maximalMinors`, `New.Selmer.matrixKernel`: the minors and the kernel.
* `New.Selmer.isLeast_length_matrixKernel`: the statement for a matrix over a commutative ring `Λ`
  and a ring homomorphism `ev : Λ →+* O` with `ev a ≠ 0`.

Notions from other files:

* `New.QuotSpan a`: the quotient ring `O / a O`.

## Relation to the literature

Known result: Length of a matrix kernel modulo `a` over a discrete valuation ring via maximal
minors. A consequence of the theorem on elementary divisors.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open Matrix Module Submodule IsDiscreteValuationRing

variable {Λ O r k : Type*} [CommRing Λ] [CommRing O] [Fintype k] [DecidableEq k]

/-- The minors of size `card k` of the matrix formed by the rows of `A` and of `a • 1`, where `k`
indexes the columns. The family of rows of `A` may be infinite. A choice of rows with a repetition
is allowed; it contributes the minor `0`. -/
def maximalMinors (A : Matrix r k Λ) (a : Λ) : Set Λ :=
  Set.range fun f : k → r ⊕ k ↦ ((A.fromRows (a • 1)).submatrix f id).det

/-- The kernel of `A` on `B ^ k`, for an `O`-module `B`: the vectors `w` such that
`∑ j, A i j • w j = 0` for every row index `i`. -/
def matrixKernel (A : Matrix r k O) (B : Type*) [AddCommMonoid B] [Module O B] :
    Submodule O (k → B) :=
  ⨅ i : r, LinearMap.ker (∑ j : k, A i j • LinearMap.proj j : (k → B) →ₗ[O] B)

omit [DecidableEq k] in
/-- A vector lies in `matrixKernel A B` exactly if every row of `A` sends it to `0`. -/
lemma mem_matrixKernel {A : Matrix r k O} {B : Type*} [AddCommMonoid B] [Module O B] {w : k → B} :
    w ∈ matrixKernel A B ↔ ∀ i : r, ∑ j : k, A i j • w j = 0 := by
  simp [matrixKernel]

variable [DVR O]

/-- Let `A` be a matrix over `Λ` with columns indexed by `k`, let `ev : Λ →+* O` be a ring
homomorphism to a discrete valuation ring (`[DVR O]`), and let `ev a ≠ 0`. The length of
`matrixKernel (A.map ev) (QuotSpan (ev a))`, the kernel of `A.map ev` on `(O / ev a) ^ k`, is the
least `addVal (ev P)`, where `P` runs over `maximalMinors A a`, the maximal minors of the matrix
formed by the rows of `A` and of `a • 1`. -/
theorem isLeast_length_matrixKernel (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) (ha : ev a ≠ 0) :
    IsLeast ((fun P : Λ ↦ addVal O (ev P)) '' maximalMinors A a)
      (length O (matrixKernel (A.map ev) (QuotSpan (ev a)))) := by
  have h_minors : maximalMinors A a = A.rowLatticeMinors a := (A.rowLatticeMinors_eq_range a).symm
  have h_ker : matrixKernel (A.map ev) (QuotSpan (ev a)) = (A.map ev).ker (QuotSpan (ev a)) := by
    ext w; simp [mem_matrixKernel]
  rw [h_minors, h_ker]
  exact Matrix.isLeast_length_ker A a ev ha

end New.Selmer

end
