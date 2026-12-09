module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Dilation
import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Vanishing
public import Lib.Adelic.Reduction.FirstMinimumShortBases
public import Lib.General.LinearAlgebra.HermitianMatrices
public import Lib.General.Measure.IdempotentKernel

/-!
# Kernels kill bounded radical-invariant functions; dilations along isotropic subspaces

The file proves that, under hypotheses stated below, integration against an idempotent kernel kills
bounded continuous functions that are left invariant under a radical, namely the elements `r` with
`(r, 1) ∈ D` for a subgroup `D` of `G × ℂˣ`
(`New.DiscreteSeries.integral_idempotentKernel_mul_eq_zero`). It also proves that, for unitary
groups, dilations along an isotropic subspace meet every conjugate of a neighbourhood of `1`
(`New.DiscreteSeries.exists_conj_mem_dilationGroup`). The second result is used for the hypothesis
`hD_near` of the first.

The imported notions used in the statements are:
* `IsIdempotentKernel e`: `e` is continuous, integrable and self-adjoint, `e 1 ≠ 0`, and the
  convolution `e * δ_x * e` is `(e x⁻¹ / e 1) • e`;
* `U J`: the group of invertible matrices `g` with `gᴴ * J * g = J`;
* `dilationGroup A`: the pairs `(g, c)` with `g ∈ U J` and `c` a unit, such that `g * A = c • A`
  and `wᴴ * J * g * v = wᴴ * J * v` whenever the columns of `v` and `w` are `J`-orthogonal to
  those of `A`.

## Relation to the literature

Known result: coefficients of integrable discrete series are cusp forms. The vanishing of constant
terms is proved for any continuous self-adjoint integrable minimal idempotent `e`, tested on bounded
continuous functions invariant under the radical, under the
hypotheses on `H`, `ℓ` and `D` stated below. Source: R. Godement, C. R. Acad. Sci. Paris 225
(1947) 521-523, 657-659; N. Wallach, Real Reductive Groups I (1988), ch. 7; the closest to the proof
here are B. Barnes, Proc. Edinburgh Math. Soc. 23 (1980), and A. Valette, Math. Ann. 294 (1992)
277-287.
-/

@[expose] public section

/-!
## A kernel kills bounded functions left invariant under a radical

`New.DiscreteSeries.integral_idempotentKernel_mul_eq_zero` is the abstract form of the vanishing of
constant terms that makes forms cuspidal. In the application `D` consists of dilations along an
isotropic subspace paired with their scale factors, and `H` is a logarithmic height.
-/

section KernelVanishing

open MeasureTheory Complex BoundedContinuousFunction

namespace New.DiscreteSeries

/-- Vanishing of constant terms. Let `G` be a second countable locally compact group with left Haar
measure and let `e` be a minimal idempotent kernel (continuous, integrable, self-adjoint, with
`e * δ_x * e` a multiple of `e`), and let `H` be a continuous function with
`|H (x * g) - H x| ≤ ℓ g`. Let `D` be a subgroup of `G × ℂˣ` such that `H (r * g) = H g - log ‖c‖`
for `(r, c) ∈ D`. Suppose that every neighbourhood `W` of `1` has a `c` with `log ‖c‖ ≠ 0` such that
for every `x` some `b ∈ W` has `(x * b * x⁻¹, c) ∈ D`. Then `∫ e g * f (x * g) = 0` for every
bounded continuous `f` with `f (r * g) = f g` whenever `(r, 1) ∈ D`.

This is meant as a step toward Harish-Chandra's theorem that `K`-finite discrete series coefficients
are cusp forms; that theorem itself is not stated here. It applies to every minimal idempotent
kernel `e` with the hypotheses on `H`, `ℓ` and `D`, and shows that `e` integrates to zero against
bounded continuous invariant functions. -/
theorem integral_idempotentKernel_mul_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasureSpace G] [BorelSpace G]
    [(volume (α := G)).IsHaarMeasure] {e : G → ℂ} (H ℓ : G → ℝ) (D : Subgroup (G × ℂˣ))
    (h_ker : IsIdempotentKernel e) (hH : Continuous H)
    (hH_lip : ∀ x g : G, |H (x * g) - H x| ≤ ℓ g)
    (hD_shift : ∀ z ∈ D, ∀ g : G, H (z.1 * g) = -Real.log ‖(z.2 : ℂ)‖ + H g)
    (hD_near : ∀ W ∈ nhds (1 : G), ∃ c : ℂˣ,
      Real.log ‖(c : ℂ)‖ ≠ 0 ∧ ∀ x : G, ∃ b ∈ W, (x * b * x⁻¹, c) ∈ D)
    (f : G →ᵇ ℂ) (hf : ∀ r : G, (r, 1) ∈ D → ∀ g : G, f (r * g) = f g) (x : G) :
    ∫ g : G, e g * f (x * g) = 0 :=
  h_ker.toTauCeti.integral_mul_comp_mul_left_eq_zero hH hH_lip
    (fun z hz g ↦ by rw [hD_shift z hz g, neg_add_eq_sub]) hD_near f hf x

end New.DiscreteSeries

end KernelVanishing

/-! ## Dilations along an isotropic subspace meeting conjugates of balls about 1 -/

section Dilations

open Matrix Submodule New U Norms.L2Operator

/-- If `g` scales a spanning family of columns `A.submatrix id f` of `A` by `μ`, then
`g * A = μ • A`. -/
private lemma mul_eq_smul_of_submatrix_eq_smul {n m s : Type*} [Fintype n]
    {g : Matrix n n ℂ} {A : Matrix n m ℂ} {f : s → m} {μ : ℂ}
    (h_span : ∀ j : m, A.col j ∈ Submodule.span ℂ (Set.range (A.submatrix id f).col))
    (h_dil : g * A.submatrix id f = μ • A.submatrix id f) :
    g * A = μ • A := by
  have h_col_eq (M : Matrix n m ℂ) (j : m) : (g * M).col j = g *ᵥ M.col j := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h_col_B (u : s) : g *ᵥ (A.submatrix id f).col u = μ • (A.submatrix id f).col u := by
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (congrArg (fun M : Matrix n s ℂ ↦ M.col u) h_dil) i
  rw [Matrix.ext_col_iff]
  intro j
  have h_col : g *ᵥ A.col j = μ • A.col j :=
    Submodule.span_induction (p := fun u _ ↦ g *ᵥ u = μ • u)
      (by rintro _ ⟨u, rfl⟩; exact h_col_B u) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [mulVec_add, h₁, h₂])
      (fun a _ _ h₁ ↦ by rw [mulVec_smul, h₁, smul_comm]) (h_span j)
  simpa [h_col_eq] using h_col

/-- Dilations near `1`. Let `J` be a hermitian involution, let the columns of `A` be isotropic for
`J`, and let `c > 0` and `x ∈ U J`, the group of `g` with `gᴴ * J * g = J`. Then some `y ∈ U J` is
within distance `c` of `1` for the operator norm, and `x * y * x⁻¹` is a dilation along `A` by the
factor `1 + c`: this element `g` has `g * A = (1 + c) • A`, and `wᴴ * J * g * v = wᴴ * J * v`
whenever `Aᴴ * J * v = 0` and `Aᴴ * J * w = 0`. -/
theorem New.DiscreteSeries.exists_conj_mem_dilationGroup {n m : Type} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℂ} {A : Matrix n m ℂ} [hJ : IsHermitianInvolution J] (hA : Aᴴ * (J * A) = 0)
    (x : U J) {c : ℝ} (hc : 0 < c) :
    ∃ y : U J,
      dist (y : Matrix n n ℂ) 1 ≤ c ∧
      (x * y * x⁻¹, Units.mk0 (1 + c : ℂ) (mod_cast (add_pos one_pos hc).ne')) ∈
        dilationGroup A := by
  -- Choose finitely many columns of `A` spanning the column space, so Tau Ceti's `[Finite m]`
  -- dilation theorem applies.
  obtain ⟨s, hs_sub, hs_span⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) (Set.range A.col)).1
      (Module.Finite.iff_fg.1 inferInstance)
  let f : s → m := fun v ↦ Classical.choose (hs_sub v.2)
  have hf (v : s) : A.col (f v) = v.1 := Classical.choose_spec (hs_sub v.2)
  let B : Matrix n s ℂ := A.submatrix id f
  have hB : Bᴴ * J * B = 0 := by
    rw [Matrix.mul_assoc]
    ext u v
    simpa [B, Matrix.mul_apply] using congrFun (congrFun hA (f u)) (f v)
  obtain ⟨y, hy_norm, hy_dil, hy_form⟩ :=
    Matrix.unitaryGroupOf.exists_norm_sub_one_le_and_conj_dilates
      hJ.isHermitian hJ.mul_self hB hc.le x
  refine ⟨y, by simpa [dist_eq_norm] using hy_norm, ?_, fun v w hv hw ↦ ?_⟩
  · -- The dilation scales each column of `B`, hence every column in their span, including `A`.
    have h_range : Set.range B.col = (s : Set (n → ℂ)) := by
      ext v
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ hf u ▸ u.2, fun hv ↦ ⟨⟨v, hv⟩, hf ⟨v, hv⟩⟩⟩
    have h_span (j : m) : A.col j ∈ Submodule.span ℂ (Set.range B.col) := by
      rw [h_range]
      exact hs_span ▸ Submodule.subset_span ⟨j, rfl⟩
    exact mul_eq_smul_of_submatrix_eq_smul h_span hy_dil
  · -- Every column of `v` and `w` is `J`-orthogonal to the columns of `B`.
    have h_orth (z : Matrix n n ℂ) (hz : Aᴴ * (J * z) = 0) (k : n) : (Bᴴ * J) *ᵥ z.col k = 0 := by
      have hBz : (Bᴴ * J) * z = 0 := by
        rw [Matrix.mul_assoc]
        ext u r
        simpa [B, Matrix.mul_apply] using congrFun (congrFun hz (f u)) r
      ext u
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hBz u) k
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      hy_form (v.col j) (w.col i) (h_orth v hv j) (h_orth w hw i)

end Dilations
