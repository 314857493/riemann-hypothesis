module

public import TauCeti.LinearAlgebra.Lagrange
public import Lib.Speed

/-!
# Sums of residues at simple poles

This file computes sums of residues of rational functions whose denominator has simple roots over a
field. Let `p = nodal univ x` be the monic polynomial with the distinct roots `x i`. The residue of
`F / p` at `x i` is `F (x i) / p' (x i)`.

## Main definitions and results

* `New.DiscreteSeries.sum_eval_div_eval_derivative_nodal` and
  `sum_eval_div_sub_mul_eval_derivative_nodal`: two sums of residues at simple poles.
* `New.DiscreteSeries.eval_derivative_nodal`: the derivative of `nodal univ x`, the monic
  polynomial with roots `x j`, at the root `x i` is the product of the `x i - x j` over `j ≠ i`.

## Relation to the literature

The residue sums rest on Lagrange interpolation.
-/

@[expose] public section

noncomputable section

section LagrangeWeights

open Finset Polynomial Lagrange

namespace New.DiscreteSeries

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of `nodal univ x`, the monic polynomial with roots `x j`, at the root `x i` is
the product of the `x i - x j` over `j ≠ i`. -/
lemma eval_derivative_nodal [CommRing R] (x : ι → R) (i : ι) :
    (derivative (nodal univ x)).eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal]

variable [Field K] {x : ι → K} {F : K[X]} (hx : Function.Injective x)
include hx

omit [DecidableEq ι] in
/-- Let `p = nodal univ x` be the monic polynomial with the distinct roots `x i` and let `F` be
monic of smaller degree. The residues `F (x i) / p' (x i)` of `F / p` add up to `1` if
`deg F + 1 = deg p` and to `0` otherwise. -/
theorem sum_eval_div_eval_derivative_nodal (hF : F.Monic)
    (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i : ι, F.eval (x i) / (derivative (nodal univ x)).eval (x i) =
      if F.natDegree + 1 = Fintype.card ι then 1 else 0 := by
  classical
  -- By Lagrange's formula the sum is the coefficient of `F` in degree `deg p - 1`.
  simp_rw [eval_derivative_nodal]
  rw [← coeff_eq_sum hx.injOn (degree_le_natDegree.trans_lt (Nat.cast_lt.2 h_degree)), card_univ]
  split_ifs with h_top
  · rw [← h_top, Nat.add_sub_cancel, hF.coeff_natDegree]
  · exact coeff_eq_zero_of_natDegree_lt (by lia)

omit [DecidableEq ι] in
/-- Let `p = nodal univ x` have the distinct roots `x i`, let `deg F < deg p` and let `c` not be a
root. The residues of `F / ((t - c) p)` at the roots of `p` add up to `-F (c) / p (c)`.
If `F (c) = 0`, the factor `t - c` cancels and the residue at `c` is zero. -/
theorem sum_eval_div_sub_mul_eval_derivative_nodal {c : K}
    (hc : ∀ i : ι, c ≠ x i) (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i : ι, F.eval (x i) / ((x i - c) * (derivative (nodal univ x)).eval (x i)) =
      -(F.eval c / (nodal univ x).eval c) := by
  -- This is the barycentric form of Lagrange's formula for `F (c)`.
  exact Lagrange.sum_eval_div_sub_mul_eval_derivative_nodal (s := univ) hx.injOn (fun i _ ↦ hc i)
    (degree_le_natDegree.trans_lt (Nat.cast_lt.2 h_degree))

end New.DiscreteSeries

end LagrangeWeights

end
