module

import Mathlib.Tactic.Linarith.NNRealPreprocessor -- shake: keep (`nlinarith` over `ℝ≥0`)
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.General.Topology
import Lib.Shimura.ComplexTheta.DimensionFormula
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Sizes

/-!
# Sizes of theta functions at torsion points: products, bounds and shift bounds

Theta functions (`New.RealComplexForm.thetaSpace`) on a complex torus `V / L`, measured at the
torsion points by a valuation `v` on `ℂ`. The degree is a form `B` (a `LatticeForm L`: it has
complex values B x y, and degrees are added and scaled by reals) with Appell–Humbert data
`New.IsAppellHumbert` and Riemann form `New.RealComplexForm.riemannForm`;
`New.RealComplexForm.thetaShift` is translation with the exponential factor that keeps the degree.
The size `New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is
`v (exp (-B x x / 2) * f x)`, and `New.ThetaTori.LatticeForm.sizes` is the set of all sizes of
degree `B`, over all multipliers χ of finite order with `New.ThetaTori.IsAmpleType`. Roots of unity
have valuation `1`, so sizes are periodic and do not see these multipliers.

* `New.ThetaTori.mul_shift_mem_sizes`: products of sizes with torsion translates of sizes are sizes.
* `New.ThetaTori.bddAbove_of_mem_sizes`, `New.ThetaTori.IsAmpleType.thetaNorm_pos`: sizes are
  bounded, and the sup norm of `f ≠ 0` is positive.
* `New.ThetaTori.dense_torsionPoints`: the vectors torsion modulo a full-rank lattice are dense.
* `New.ThetaTori.LatticeForm.HasShiftBound`: the bound `φ ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)`. It passes
  from `B` to `B'` when the Riemann form of `B - B'` is positive
  (`New.ThetaTori.LatticeForm.HasShiftBound.of_isPosRiemann_sub`), and with `C = 1` it compares
  products of translates (`New.ThetaTori.mul_le_iSup_of_hasShiftBound`).

Notions from other files:
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.RealComplexForm.dualLattice`: The dual of L for the Riemann form E of B: the v in V with E(v,
  l) an integer for all l in L.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

@[expose] public section

noncomputable section

namespace New.ThetaTori

open Function Complex NNReal Module Filter Submodule Set Quotient ZSpan thetaSpace

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}

/-! ### Definitions -/

/-- The ℤ-submodule of the vectors a of V with na in L for some n ≠ 0: the preimage in V of the
torsion subgroup of V/L. -/
def torsionPoints (L : Submodule ℤ V) : Submodule ℤ V :=
  ((torsion' ℤ (V ⧸ L) (nonZeroDivisors ℕ)).comap L.mkQ).copy {a : V | ∃ n ≠ (0 : ℕ), n • a ∈ L}
    (by simp [← mk_smul])

variable (v : Valuation ℂ ℝ≥0) (B B' : LatticeForm L)

/-- (L, B, χ) is an Appell–Humbert datum (the Riemann form E of B is integral on L, and χ is a
nonvanishing multiplier on L) with positive Riemann form, and χ has finite order on L: χⁿ = 1 there
for some n ≠ 0. -/
structure IsAmpleType (χ : V → ℂ) extends isAppellHumbert : IsAppellHumbert B χ,
  isPosRiemann : IsPosRiemann B where
  /-- The multiplier `χ` has finite order on `L`. -/
  finite_order : ∃ n ≠ (0 : ℕ), ∀ l ∈ L, χ l ^ n = 1

namespace LatticeForm

/-- The size of f at a vector x of V of finite order modulo L: the value
v(exp(−B(x, x)/2)·f(x)). -/
def sizeAt (f : V → ℂ) (x : torsionPoints L) : ℝ≥0 := v (B.thetaShift x f 0)

/-- The sup norm of f in degree B: the supremum of its sizes `New.ThetaTori.LatticeForm.sizeAt` over
all torsion points of V/L. -/
abbrev thetaNorm (v : Valuation ℂ ℝ≥0) (f : V → ℂ) : ℝ≥0 := iSup (B.sizeAt v f)

/-- The sizes of degree B: the functions `New.ThetaTori.LatticeForm.sizeAt` of f on the torsion
points of V/L, for f a theta function of type (B, χ) (f is holomorphic, and for l in L, f(z + l) is
χ(l) times an exponential factor fixed by B, times f(z)), with any χ such that
`New.ThetaTori.IsAmpleType` holds for B and χ (a twisted theta function of degree B). -/
inductive IsSize : (torsionPoints L → ℝ≥0) → Prop
  /-- For `f` in `B.thetaSpace χ` with `IsAmpleType B χ`, the function `B.sizeAt v f` belongs to
  `LatticeForm.sizes`. -/
  | of_mem_thetaSpace {χ f : V → ℂ} : IsAmpleType B χ → f ∈ B.thetaSpace χ → IsSize (B.sizeAt v f)

/-- The set of the functions satisfying `New.ThetaTori.LatticeForm.IsSize` (`Set` is a structure, so
an inductive predicate cannot be a `Set` directly). -/
abbrev sizes : Set (torsionPoints L → ℝ≥0) := {φ | B.IsSize v φ}

end LatticeForm

/-- The analytic form of good reduction of V/L at v: for all degrees B, C and all sizes φ, ψ of
these degrees (sizes of twisted theta functions f, g), the sup norm of the product φψ, the size of
fg, is the product of the sup norms. -/
def HasMultiplicativeNorm (L : Submodule ℤ V) : Prop :=
  ∀ ⦃B C : LatticeForm L⦄ ⦃φ ψ : ↥(torsionPoints L) → ℝ≥0⦄, φ ∈ B.sizes v →
    ψ ∈ C.sizes v →
    iSup (φ * ψ) = iSup φ * iSup ψ

/-- The conditions of `New.ThetaTori.IsAmpleType`, plus three more. Some natural N with v(N) = 1
maps the dual lattice of L into L. The level r > 1 has v(r) = 1. The sup norm is multiplicative
(`New.ThetaTori.HasMultiplicativeNorm`). -/
structure HasGoodReduction (χ : V → ℂ) (v : Valuation ℂ ℝ≥0) (r : ℕ) extends IsAmpleType B χ where
  /-- Some natural number of valuation `1` multiplies the dual lattice of `L` into `L`. -/
  dual_torsion : ∃ N : ℕ, v N = 1 ∧ ∀ a ∈ B.dualLattice, N • a ∈ L
  /-- The level `r` has valuation `1`. -/
  val_eq_one : v r = 1
  /-- The level `r` is at least `2`. -/
  one_lt : 1 < r
  /-- The sup norm of theta functions on the torsion points is multiplicative. -/
  hasMultiplicativeNorm : HasMultiplicativeNorm v L

/-- For the size function φ of every twisted theta function of degree B, (sup φ)² ≤ C · sup_x
φ(x) φ(x + w), x over the torsion points. -/
def LatticeForm.HasShiftBound (w : ↥(torsionPoints L)) (C : ℝ≥0) : Prop :=
  ∀ φ ∈ B.sizes v, ∀ y : ↥(torsionPoints L),
    φ y ^ 2 ≤ C * ⨆ x : ↥(torsionPoints L), φ x * φ (x + w)

open LatticeForm

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ g : V → ℂ}
  {φ ψ : ↥(torsionPoints L) → ℝ≥0} {C : ℝ≥0} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

/-! ### Products, translates and periodicity of sizes -/

/-- The size of the product `f * g` in degree `B + B'` is the product of the size of `f` in degree
`B` and the size of `g` in degree `B'`. -/
@[simp]
lemma sizeAt_mul : (B + B').sizeAt v (f * g) = B.sizeAt v f * B'.sizeAt v g := by
  ext
  simp [sizeAt]

/-- The size of `f ^ n` in degree `n • B` is the `n`-th power of the size of `f` in degree `B`. -/
lemma sizeAt_pow : (n • B).sizeAt v (f ^ n) = B.sizeAt v f ^ n := by
  ext
  simp [sizeAt]

/-- An `n`-th root of unity `ζ` in `ℂ`, with `n ≠ 0`, has valuation `v ζ = 1`. -/
lemma valuation_eq_one_of_pow_eq_one {ζ : ℂ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) : v ζ = 1 := by
  simpa [hn] using congrArg v hζ

/-- Let `B` carry an Appell–Humbert datum (`New.IsAppellHumbert`), with Riemann form `E`. At torsion
points `a`, `b` the number `exp (π i E(a, b))` is a root of unity, so it has valuation `1`. -/
lemma _root_.New.IsAppellHumbert.valuation_exp_riemannForm (hB : IsAppellHumbert B χ)
    (a b : torsionPoints L) :
    v (exp (Real.pi * I * B.riemannForm a b)) = 1 := by
  obtain ⟨a, n, hn, ha⟩ := a
  obtain ⟨b, m, hm, hb⟩ := b
  -- `n • a` and `m • b` lie in `L`, so the exponential is a root of unity
  exact valuation_eq_one_of_pow_eq_one (n := 2 * n * m) (by simp [hn, hm])
    (hB.exp_riemannForm_pow_eq_one ha hb)

/-- The size at `x` of the translate `B.thetaShift w f` is the size of `f` at `x + w`, for torsion
points `w`, `x`. -/
lemma _root_.New.IsAppellHumbert.sizeAt_thetaShift (hB : IsAppellHumbert B χ)
    (w x : torsionPoints L) :
    B.sizeAt v (B.thetaShift w f) x = B.sizeAt v f (x + w) := by
  simp [sizeAt, hB.thetaShift_thetaShift, hB.valuation_exp_riemannForm]

/-- Sizes are periodic modulo `L`: a size `φ` of degree `B` takes the same value at two torsion
points with the same class in `V ⧸ L`. -/
lemma factorsThrough_mkQ_of_mem_sizes (hφ : φ ∈ B.sizes v) :
    FactorsThrough φ fun x : ↥(torsionPoints L) ↦ L.mkQ x := by
  obtain @⟨χ, f, ⟨hAH, -, n, hn, hχ⟩, hf⟩ := hφ
  intro x y h_mkQ
  have hxy : (x - y : V) ∈ L := SModEq.sub_mem.mp h_mkQ
  -- Translation by `x - y ∈ L` multiplies `f` by the root of unity `χ (x - y)`, of valuation 1.
  calc
    B.sizeAt v f x = B.sizeAt v (B.thetaShift (x - y : torsionPoints L) f) y := by
      rw [hAH.sizeAt_thetaShift, add_sub_cancel]
    _ = B.sizeAt v f y := by
      simp [thetaShift_of_mem hf hxy, valuation_eq_one_of_pow_eq_one hn (hχ _ hxy), sizeAt]

/-- Let `φ` and `ψ` be sizes of degrees `B` and `B'`. For every torsion point `w` the function
`x ↦ φ x * ψ (x + w)` is a size of degree `B + B'`. -/
lemma mul_shift_mem_sizes (hφ : φ ∈ B.sizes v) (hψ : ψ ∈ B'.sizes v) (w : ↥(torsionPoints L)) :
    (fun x : ↥(torsionPoints L) ↦ φ x * ψ (x + w)) ∈ (B + B').sizes v := by
  obtain @⟨χ, f, ⟨hB, hB_pos, n, hn, hχ⟩, hf⟩ := hφ
  obtain @⟨χ', g, ⟨hB', hB'_pos, m, hm, hχ'⟩, hg⟩ := hψ
  obtain ⟨w, r, hr, hrw⟩ := w
  -- The product is the size of `f` times the translate of `g` by `w`. Translation twists the
  -- multiplier of `g` by `B'.riemannPhase l w`, a root of unity because a multiple `r • w` lies in
  -- `L`.
  have h_pos : IsPosRiemann (B + B') :=
    ⟨fun u hu ↦ by
      simp only [map_add, LinearMap.add_apply]
      exact add_pos (hB_pos.riemannForm_pos u hu) (hB'_pos.riemannForm_pos u hu)⟩
  have h_order : ∀ l ∈ L, (χ * fun l ↦ χ' l * B'.riemannPhase l w) l ^ (n * m * r) = 1 := by
    intro l hl
    simpa [mul_pow, pow_mul, pow_right_comm _ n, ← exp_nsmul, hχ l hl, hχ' l hl, mul_assoc] using
      hB'.exp_riemannForm_pow_eq_one (nsmul_mem hl (n * m)) hrw
  have h_ample : IsAmpleType (B + B') (χ * fun l ↦ χ' l * B'.riemannPhase l w) :=
    ⟨hB.add (.mul_riemannPhase w), h_pos, n * m * r, mul_ne_zero (mul_ne_zero hn hm) hr, h_order⟩
  have h_eq : (B + B').sizeAt v (f * B'.thetaShift w g) =
      fun x : ↥(torsionPoints L) ↦ B.sizeAt v f x * B'.sizeAt v g (x + ⟨w, r, hr, hrw⟩) := by
    funext x
    rw [sizeAt_mul, Pi.mul_apply, hB'.sizeAt_thetaShift ⟨w, r, hr, hrw⟩ x]
  exact h_eq.subst (IsSize.of_mem_thetaSpace h_ample (mul hf (hB'.thetaShift_mem hg w)))

/-- If `(B, χ)` and `(B', ζ)` satisfy `New.ThetaTori.IsAmpleType` and the Riemann form of
`B + -B'` is positive, then `(B + -B', χ * ζ⁻¹)` satisfies `IsAmpleType`. -/
lemma IsAmpleType.add_neg {ζ : V → ℂ} (h_ample : IsAmpleType B χ) (h_ample' : IsAmpleType B' ζ)
    (h_pos : IsPosRiemann (B + -B')) : IsAmpleType (B + -B') (χ * ζ⁻¹) := by
  obtain ⟨n, hn, hχ⟩ := h_ample.finite_order
  obtain ⟨m, hm, hζ⟩ := h_ample'.finite_order
  refine ⟨h_ample.add h_ample'.isAppellHumbert.neg, h_pos, n * m, mul_ne_zero hn hm, fun l hl ↦ ?_⟩
  simp only [Pi.mul_apply, Pi.inv_apply, mul_pow, inv_pow]
  rw [pow_mul, hχ l hl, one_pow, one_mul, mul_comm n m, pow_mul, hζ l hl, one_pow, inv_one]

variable [IsFullRankLattice L]

/-! ### Finiteness and density of torsion points -/

/-- A function on the torsion points that depends only on the class modulo `L` takes finitely many
values on the points `x` with `n • x ∈ L`, for `n ≠ 0`. -/
lemma finite_range_nsmul_torsion {α : Type*} {p : torsionPoints L → α} (hn : n ≠ 0)
    (hp : p.FactorsThrough fun x : ↥(torsionPoints L) ↦ L.mkQ x) :
    (range fun x : L.comap (n • (torsionPoints L).subtype) ↦ p x).Finite := by
  have : HasUniqueDiv V := .of_isTorsionFree ℂ V
  have hL : torsionPoints L = L.torsionPoints := by
    ext a; exact Submodule.mem_torsionPoints_iff.symm
  generalize hT : torsionPoints L = T at p hp ⊢
  rw [hL] at hT; subst hT
  exact Submodule.finite_range_on_nsmul_torsionPoints_of_factorsThrough_mkQ hn hp

/-- A full-rank lattice `L` in `V` is cocompact: some compact set meets every coset of `L`. -/
lemma isCocompact_of_isFullRankLattice : L.toAddSubgroup.IsCocompact := by
  let b := (finBasis ℤ L).ofZLatticeBasis ℝ
  refine ⟨b.parallelepiped, b.parallelepiped.isCompact, fun x ↦ ?_⟩
  -- Every coset meets the fundamental domain, which lies in the compact parallelepiped.
  obtain ⟨z, hz, -⟩ := exist_unique_vadd_mem_fundamentalDomain b x
  exact ⟨z, ((finBasis ℤ L).ofZLatticeBasis_span ℝ).le z.property,
    fundamentalDomain_subset_parallelepiped b hz⟩

/-- A set is dense if it contains lattices of arbitrarily small mesh. The mesh is given by a
continuous linear map `d` arbitrarily close to zero, with a left inverse `c` identifying the
lattice as the preimage of `L`. -/
lemma dense_of_small_mesh {s : Set V}
    (h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → y ∈ s) : Dense s := by
  obtain ⟨K, hK, h_cover⟩ := isCocompact_of_isFullRankLattice (L := L)
  intro z
  refine mem_closure_iff.2 fun U hU hz ↦ ?_
  -- For small enough `d`, the translate `z - d K` fits inside `U`.
  have h_mem : ∀ᶠ d : V →L[ℂ] V in nhds 0, ∀ u ∈ K, z - d u ∈ U :=
    hK.eventually_forall_mem (fun (d : V →L[ℂ] V) u ↦ z - d u) U (by
      intro u hu
      simpa using hU.mem_nhds hz)
  obtain ⟨d, ⟨c, hcd, h_lattice⟩, hd⟩ := (h_small.and_eventually h_mem).exists
  -- Write `l + c z ∈ K` for some `l ∈ L`. The corresponding point maps to `-l` under `c`.
  obtain ⟨l, hl, hu⟩ := h_cover (c z)
  refine ⟨z - d (l + c z), hd _ hu, h_lattice _ ?_⟩
  simpa [hcd] using hl

/-- A continuous function that vanishes on lattices of arbitrarily small mesh is zero. -/
lemma eq_zero_of_small_mesh (hf : Continuous f)
    (h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0) :
    f = 0 :=
  Continuous.ext_on (dense_of_small_mesh (s := {y | f y = 0}) h_small) hf continuous_const
    (fun _ hy ↦ hy)

/-- The vectors in `V` that are torsion modulo the full-rank lattice `L` are dense. -/
lemma dense_torsionPoints : Dense (torsionPoints L : Set V) := by
  -- The torsion points contain the lattices `n⁻¹ L`, of mesh tending to zero.
  have h_mesh : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (1 : V →L[ℂ] V)) atTop (nhds 0) :=
    tendsto_inv_atTop_nhds_zero_nat.zero_smul_const _
  -- For `d = n⁻¹ • 1`, the map `c = n • 1` is a left inverse.
  refine dense_of_small_mesh (L := L) <|
    h_mesh.frequently ((eventually_ne_atTop 0).frequently.mono fun n hn ↦ ?_)
  refine ⟨n, fun y ↦ ?_, fun _ hy ↦ ⟨n, hn, hy⟩⟩
  simp [← smul_assoc, hn]

/-- A continuous function that vanishes on the torsion points is zero. -/
lemma eq_zero_of_torsionPoints (hf : Continuous f) (h_zero : ∀ x : torsionPoints L, f x = 0) :
    f = 0 :=
  Continuous.ext_on dense_torsionPoints hf continuous_const fun x hx ↦ h_zero ⟨x, hx⟩

omit [IsFullRankLattice L] in
/-- A fixed point argument for the constant in `New.ThetaTori.LatticeForm.HasShiftBound`, for a
family of degrees `B i` with translations `w i`. Suppose that some constant `D₀` serves every
`B i` with `w i`, and that whenever a constant `D` serves every `B i` with `w i`, the constant
`D * C` serves every `B i + B i` with `w i`. Then `C` serves every `B i` with `w i`. -/
lemma LatticeForm.HasShiftBound.of_doubling {ι : Sort*} (B : ι → LatticeForm L)
    (w : ι → torsionPoints L) (h_nonempty : ∃ D₀ : ℝ≥0, ∀ i : ι, (B i).HasShiftBound v (w i) D₀)
    (h_double : ∀ D : ℝ≥0, (∀ i : ι, (B i).HasShiftBound v (w i) D) →
      ∀ i : ι, (B i + B i).HasShiftBound v (w i) (D * C)) :
    ∀ i : ι, (B i).HasShiftBound v (w i) C := by
  -- `P D`: the constant `D` serves every degree `B i` with its translation `w i`; such a `D`
  -- is called admissible.
  let P (D : ℝ≥0) : Prop := ∀ i : ι, (B i).HasShiftBound v (w i) D
  have h_ne : Nonempty (Subtype P) := nonempty_subtype.mpr h_nonempty
  -- The infimum `D` of all admissible constants is admissible.
  set D : ℝ≥0 := ⨅ D' : Subtype P, D'.val
  have hD : P D := fun i φ hφ y ↦ le_iInf_mul fun D' : Subtype P ↦ D'.property i φ hφ y
  -- Apply `h_double` to the square `φ ^ 2` and take square roots: `√(D * C)` is admissible too.
  have hsqrt : P (sqrt (D * C)) := by
    intro i φ hφ
    have h_sq_mem : (fun x ↦ φ x * φ (x + 0)) ∈ (B i + B i).sizes v := mul_shift_mem_sizes hφ hφ 0
    simpa [← sq, ← le_sqrt_iff_sq_le, sqrt_mul] using h_double D hD i _ h_sq_mem
  -- Hence `D ^ 2 ≤ D * C`, that is `D ≤ C`.
  have hsq : D ^ 2 ≤ D * C :=
    le_sqrt_iff_sq_le.mp (ciInf_le' Subtype.val (⟨_, hsqrt⟩ : Subtype P))
  have hDC : D ≤ C := by nlinarith
  intro i φ hφ y
  calc φ y ^ 2 ≤ D * ⨆ x, φ x * φ (x + w i) := hD i φ hφ y
    _ ≤ C * ⨆ x, φ x * φ (x + w i) := by gcongr

section SizeBounds

variable (hφ : φ ∈ B.sizes v)
include hφ

/-- Let `L` be a full lattice in a finite-dimensional complex space `V`, and let `v` be an
ℝ≥0-valued valuation on ℂ. A size φ of degree `B` is the function `sizeAt` of `f` on the torsion
points of `V/L`, where `f` is a theta function of type (`B`, χ) for some χ with `IsAmpleType B χ`.
Every such φ is bounded above. -/
lemma bddAbove_of_mem_sizes : BddAbove (range φ) := by
  obtain @⟨χ, g, h_ample, hg⟩ := hφ
  let D : TauCeti.AppellHumbertData L :=
    { form := B
      re_form_comm := h_ample.re_symm
      semichar l := ⟨χ l, mem_sphere_zero_iff_norm.mpr (h_ample.norm_eq_one l l.property)⟩
      semichar_add_eq_circleExp_mul_mul l m := by
        ext
        simp only [Submodule.coe_add, h_ample.semicharacter l l.property m m.property,
          riemannForm_def]
        rw [mul_comm (χ l * χ m), ← mul_assoc]
        congr 2
        push_cast
        field_simp [Real.pi_ne_zero] }
  have hD : D.IsAmpleType :=
    { isPositive := TauCeti.AppellHumbertData.isPositive_iff_hasPositiveRiemannForm.mpr
        (ContinuousLinearMap.hasPositiveRiemannForm_iff.mpr fun u hu ↦ by
          simpa [D, ContinuousLinearMap.riemannForm_apply, riemannForm_def] using
            h_ample.isPosRiemann.riemannForm_pos u hu)
      isOfFinOrder_semichar := by
        obtain ⟨n, hn, hχ⟩ := h_ample.finite_order
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, funext fun l ↦ by
          rw [Pi.pow_apply, Pi.one_apply]
          exact Subtype.ext (by rw [Circle.coe_pow, Circle.coe_one]; exact hχ l l.property)⟩ }
  have hbdd := TauCeti.AppellHumbertData.bddAbove_of_mem_thetaSizes (v := v) (B := B)
    (TauCeti.AppellHumbertData.mem_thetaSizes_iff.mpr ⟨D, rfl, hD, g,
      (D.mem_thetaSpace_iff).mpr ⟨hg.1, fun l z ↦ by
        simpa [D, TauCeti.AppellHumbertData.factor_def] using hg.2 l l.property z⟩, rfl⟩)
  refine hbdd.mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨x.1, Submodule.mem_torsionPoints_iff.mpr x.2⟩, ?_⟩
  simp [sizeAt, thetaShift_apply, TauCeti.AppellHumbertData.thetaSize_apply]

/-- Each value `φ x` of a size `φ` of degree `B` (an element of `LatticeForm.sizes`) is at most
the supremum of `φ` over the torsion points. -/
lemma le_iSup_of_mem_sizes (x : ↥(torsionPoints L)) : φ x ≤ iSup φ :=
  le_ciSup (bddAbove_of_mem_sizes hφ) x

omit hφ in
/-- A periodic log-convex sequence `ρ : ℕ → ℝ≥0` — satisfying `ρ 0 = ρ n` for some `n ≠ 0` and
`ρ (k + 1) * ρ (k + 1) ≤ ρ k * ρ (k + 2)` for all `k` — satisfies `ρ 1 ≤ ρ 0`. -/
private lemma apply_one_le_apply_zero_of_periodic_of_logConvex {ρ : ℕ → ℝ≥0} (hn : n ≠ 0)
    (h_per : ρ 0 = ρ n) (h_convex : ∀ k : ℕ, ρ (k + 1) * ρ (k + 1) ≤ ρ k * ρ (k + 1 + 1)) :
    ρ 1 ≤ ρ 0 := by
  -- If `ρ 0 < ρ 1`, log-convexity forces `ρ` to be strictly increasing, against `ρ n = ρ 0`.
  by_contra! h_lt
  have h_step (k : ℕ) : ρ k < ρ (k + 1) := by
    induction k with
    | zero => exact h_lt
    -- `ρ k * ρ (k + 1) < ρ (k + 1) ^ 2 ≤ ρ k * ρ (k + 2)`
    | succ k ih => nlinarith [h_convex k, (zero_le : 0 ≤ ρ k)]
  exact (strictMono_nat_of_lt_succ h_step hn.pos).ne h_per

/-- Let `L` be a full-rank lattice in `V`, `v` a valuation on ℂ, `x`, `y`, `w` torsion points, and
φ, ψ sizes of degrees `B`, `B'` (`sizes`: functions x ↦ v(exp(−B(x, x)/2)·f(x)) on the torsion
points, for f a twisted theta function of degree B). Suppose every size ρ of degree B + B' satisfies
(sup ρ)² ≤ sup_z ρ(z)·ρ(z + (y − x − w)), which is `HasShiftBound` for y − x − w with C = 1. Then
φ(x)ψ(y) ≤ sup_z φ(z)ψ(z + w). -/
lemma mul_le_iSup_of_hasShiftBound (hψ : ψ ∈ B'.sizes v)
    (h_shift : (B + B').HasShiftBound v (y - x - w) 1) :
    φ x * ψ y ≤ ⨆ z : ↥(torsionPoints L), φ z * ψ (z + w) := by
  -- With `d = y - x - w`, let `ρ k` be the sup of `φ · ψ (· + w + k d)`. Then `ρ n = ρ 0` for
  -- some `n ≠ 0` and `ρ` is log-convex, so `ρ 1 ≤ ρ 0`.
  set d : torsionPoints L := y - x - w with hd
  let ρ (k : ℕ) : ℝ≥0 := ⨆ z, φ z * ψ (z + (w + k • d))
  have h_le (k : ℕ) (z : torsionPoints L) : φ z * ψ (z + (w + k • d)) ≤ ρ k :=
    le_iSup_of_mem_sizes (mul_shift_mem_sizes hφ hψ _) z
  obtain ⟨n, hn, hnd⟩ := d.property
  -- `n • d` lies in the lattice, and sizes are periodic
  have h_per : ρ 0 = ρ n :=
    iSup_congr fun z ↦
      congrArg _ (factorsThrough_mkQ_of_mem_sizes hψ (by simpa [← mk_smul] using hnd))
  -- log-convexity: the hypothesis for the size `F = φ · ψ (· + w + (k + 1) d)`, with the four
  -- factors of `F z * F (z + d)` regrouped
  have h_convex (k : ℕ) : ρ (k + 1) * ρ (k + 1) ≤ ρ k * ρ (k + 1 + 1) := by
    let F (z : torsionPoints L) : ℝ≥0 := φ z * ψ (z + (w + (k + 1) • d))
    calc ρ (k + 1) * ρ (k + 1) = ⨆ z, F z ^ 2 := by rw [← sq, iSup_pow]
      _ ≤ 1 * ⨆ z, F z * F (z + d) := ciSup_le' (h_shift _ (mul_shift_mem_sizes hφ hψ _))
      _ = ⨆ z, φ (z + d) * ψ (z + d + (w + k • d)) * (φ z * ψ (z + (w + (k + 1 + 1) • d))) := by
        rw [one_mul]
        refine iSup_congr fun z ↦ ?_
        dsimp only [F]
        have h1 : z + d + (w + k • d) = z + (w + (k + 1) • d) := by rw [succ_nsmul]; abel
        have h2 : z + (w + (k + 1 + 1) • d) = z + d + (w + (k + 1) • d) := by rw [succ_nsmul]; abel
        rw [h1, h2]
        ring
      _ ≤ ρ k * ρ (k + 1 + 1) := ciSup_le' fun z ↦ mul_le_mul' (h_le k (z + d)) (h_le _ z)
  have h_one : φ x * ψ y ≤ ρ 1 := by simpa [ρ, hd] using h_le 1 x
  simpa [ρ] using
    h_one.trans (apply_one_le_apply_zero_of_periodic_of_logConvex hn h_per h_convex)

end SizeBounds

omit [IsFullRankLattice L] in
/-- If `B` and `χ` satisfy `IsAmpleType`, then so do `n • B` and `χ ^ n` for `n ≠ 0`. -/
lemma IsAmpleType.nsmul (h_ample : IsAmpleType B χ) (hn : n ≠ 0) : IsAmpleType (n • B) (χ ^ n) := by
  obtain ⟨m, hm, hχm⟩ := h_ample.finite_order
  exact ⟨h_ample.isAppellHumbert.nsmul n, h_ample.isPosRiemann.nsmul hn, m, hm,
    fun l hl ↦ by rw [Pi.pow_apply, pow_right_comm, hχm l hl, one_pow]⟩

/-- The sup norm `B.thetaNorm v f` of a nonzero theta function `f` of type `(B, χ)` is positive. -/
lemma IsAmpleType.thetaNorm_pos (h_ample : IsAmpleType B χ) (hf : f ∈ B.thetaSpace χ)
    (h_ne : f ≠ 0) : 0 < B.thetaNorm v f := by
  -- `f` is nonzero at some torsion point, and there its size is positive.
  have h_not_zero : ¬∀ x : torsionPoints L, f x = 0 :=
    mt (eq_zero_of_torsionPoints hf.1.continuous) h_ne
  simpa [sizeAt, thetaShift, lt_ciSup_iff (bddAbove_of_mem_sizes ⟨h_ample, hf⟩), v.pos_iff]
    using h_not_zero

/-- Given an Appell–Humbert datum `(B, χ)` with positive Riemann form on a full-rank lattice `L`,
theta functions `f` of Appell–Humbert type `(B', ζ)` and `g` of type `(B + -B', χ * ζ⁻¹)`, and a
vector `t` in `V` torsion modulo `L`, there is a vector `u` in `V` torsion modulo `L` such that
the product of translates `B'.thetaShift (u - t) f * (B + -B').thetaShift u g` is a theta
function of type `(B, χ)`. -/
lemma exists_torsion_thetaShift_mul_mem {ζ : V → ℂ} (hB : IsAppellHumbert B χ)
    (h_pos : IsPosRiemann B) (hζ : IsAppellHumbert B' ζ) (hf : f ∈ B'.thetaSpace ζ)
    (hg : g ∈ (B + -B').thetaSpace (χ * ζ⁻¹)) (t : torsionPoints L) :
    ∃ u : torsionPoints L,
      B'.thetaShift (u - t) f * (B + -B').thetaShift u g ∈ B.thetaSpace χ := by
  -- With `E`, `E'` the Riemann forms of `B`, `B'`, solve `E(u, ·) = E'(t, ·)`. If `r • t ∈ L`,
  -- then `r • u` lies in the dual lattice of `B`, so `u` is torsion.
  obtain ⟨N, hN, hNL⟩ := hB.exists_nsmul_mem_of_mem_dualLattice (hp := h_pos)
  let u₀ : V := (B.riemannForm.toDual h_pos.nondegenerate).symm (B'.riemannForm t)
  have hu₀ (y : V) : B.riemannForm u₀ y = B'.riemannForm t y := by simp [u₀]
  obtain ⟨r, hr, hrt⟩ := t.property
  have h_dual : r • u₀ ∈ B.dualLattice := fun l hl ↦ by
    simpa [hu₀] using hζ.le_dualLattice hrt l hl
  let u : torsionPoints L := ⟨u₀, N * r, mul_ne_zero hN hr,
    by simpa [mul_smul] using hNL _ h_dual⟩
  refine ⟨u, ?_⟩
  -- The exponents `E'(l, u - t)` and `E(l, u) - E'(l, u)` that twist the multipliers cancel.
  suffices B'.thetaShift (u - t) f * (B + -B').thetaShift u g ∈ (B' + (B + -B')).thetaSpace χ by
    rwa [show B' + (B + -B') = B by rw [add_left_comm, add_neg_cancel, add_zero]] at this
  refine (mul (hζ.thetaShift_mem hf (u - t)) ((hB.add hζ.neg).thetaShift_mem hg u)).imp_right
    fun h_per l hl z ↦ ?_
  rw [h_per l hl z]
  refine congrArg (· * _) (congrArg (· * _) ?_)
  have h_eq : B'.riemannForm l (↑u - ↑t) + (B + -B').riemannForm l ↑u = 0 := by
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, map_sub]
    rw [riemannForm_swap (B := B) (↑u) l, hu₀ l, ← riemannForm_swap (B := B') (↑t) l]
    ring
  -- The opposite arguments give inverse phases, and the two factors of ζ cancel.
  simp only [Pi.mul_apply, Pi.inv_apply, RealComplexForm.riemannPhase,
    eq_neg_of_add_eq_zero_left h_eq, AddChar.map_neg_eq_inv, Circle.coe_inv]
  field_simp [hζ.ne_zero hl]

variable (x y) in
/-- Let `v : Valuation ℂ ℝ≥0` be a valuation on `ℂ`, let `(B, χ)`, `(B', ζ)`, and
`(B + -B', χ * ζ⁻¹)` satisfy `IsAmpleType`, and let `f ∈ B'.thetaSpace ζ` and
`g ∈ (B + -B').thetaSpace (χ * ζ⁻¹)`. If every theta function of type `(B, χ)` satisfies the bound
of `LatticeForm.HasShiftBound` with respect to `v` for `w` with constant `C`, then for all torsion
points `x` and `y`, the sizes `φ = B'.sizeAt v f` and `σ = (B + -B').sizeAt v g` satisfy
`φ x ^ 2 * σ y ^ 2 ≤ C * ((⨆ z, φ z * φ (z + w)) * iSup σ ^ 2)`. -/
private lemma sizeAt_sq_mul_sizeAt_sq_le {ζ : V → ℂ} (h_ample : IsAmpleType B χ)
    (h_ample_B' : IsAmpleType B' ζ) (h_ample' : IsAmpleType (B + -B') (χ * ζ⁻¹))
    (hf : f ∈ B'.thetaSpace ζ) (hg : g ∈ (B + -B').thetaSpace (χ * ζ⁻¹))
    (h_shift : ∀ h ∈ B.thetaSpace χ, ∀ z₀ : ↥(torsionPoints L),
      B.sizeAt v h z₀ ^ 2 ≤
        C * ⨆ z : ↥(torsionPoints L), B.sizeAt v h z * B.sizeAt v h (z + w)) :
    B'.sizeAt v f x ^ 2 * (B + -B').sizeAt v g y ^ 2 ≤
      C * ((⨆ z, B'.sizeAt v f z * B'.sizeAt v f (z + w)) *
        iSup ((B + -B').sizeAt v g) ^ 2) := by
  have hφ : B'.sizeAt v f ∈ B'.sizes v := IsSize.of_mem_thetaSpace h_ample_B' hf
  have hσ : (B + -B').sizeAt v g ∈ (B + -B').sizes v := ⟨h_ample', hg⟩
  set φ : torsionPoints L → ℝ≥0 := B'.sizeAt v f
  set σ : torsionPoints L → ℝ≥0 := (B + -B').sizeAt v g
  -- Choose translates of `f` and `g` whose product has type `(B, χ)`, apply `h_shift`, and bound
  -- the two factors of `σ` on the right by `iSup σ`.
  let t : torsionPoints L := y - x
  obtain ⟨u, h_mem⟩ := exists_torsion_thetaShift_mul_mem h_ample.isAppellHumbert
    h_ample.isPosRiemann h_ample_B'.isAppellHumbert hf hg t
  have h_size (z : torsionPoints L) :
      B.sizeAt v (B'.thetaShift (u - t) f * (B + -B').thetaShift u g) z =
        φ (z + (u - t)) * σ (z + u) := by
    rw [show B.sizeAt v = (B' + (B + -B')).sizeAt v by
      rw [← sub_eq_add_neg, add_sub_cancel], sizeAt_mul, Pi.mul_apply]
    exact congrArg₂ (· * ·) (h_ample_B'.sizeAt_thetaShift (u - t) z)
      (h_ample'.sizeAt_thetaShift u z)
  calc
    φ x ^ 2 * σ y ^ 2 = (φ (y - u + (u - t)) * σ (y - u + u)) ^ 2 := by
      dsimp only [t]
      rw [sub_add_sub_cancel, sub_add_cancel, sub_sub_cancel, mul_pow]
    _ ≤ C * ⨆ z, φ (z + (u - t)) * σ (z + u) * (φ (z + w + (u - t)) * σ (z + w + u)) := by
      simp only [← h_size]
      exact h_shift _ h_mem _
    _ ≤ C * ((⨆ z, φ z * φ (z + w)) * iSup σ ^ 2) := by
      gcongr
      refine ciSup_le' fun z ↦ ?_
      rw [mul_mul_mul_comm, add_right_comm z w, sq]
      gcongr
      exacts [le_iSup_of_mem_sizes (mul_shift_mem_sizes hφ hφ w) _, le_iSup_of_mem_sizes hσ _,
        le_iSup_of_mem_sizes hσ _]

/-- Let L be a lattice of full rank in the finite-dimensional complex space V, let (L, B, χ) satisfy
`New.ThetaTori.IsAmpleType`, and let the Riemann form of B − B' be positive. If the bound of
`New.ThetaTori.LatticeForm.HasShiftBound` for w with constant C holds for the sizes of all theta
functions of type (B, χ), then it holds in degree B'. -/
lemma LatticeForm.HasShiftBound.of_isPosRiemann_sub (h_ample : IsAmpleType B χ)
    (h_pos : IsPosRiemann (B + -B'))
    (h_shift : ∀ f ∈ B.thetaSpace χ, ∀ y : ↥(torsionPoints L),
      B.sizeAt v f y ^ 2 ≤
        C * ⨆ x : ↥(torsionPoints L), B.sizeAt v f x * B.sizeAt v f (x + w)) :
    B'.HasShiftBound v w C := by
  -- Let `φ` be the size of `f`, of degree `B'` and multiplier `ζ`, and `σ` the size of a nonzero
  -- `g` of degree `B - B'` and multiplier `χ / ζ`. Apply `sizeAt_sq_mul_sizeAt_sq_le`, take the
  -- sup over `s` on the left, and cancel `iSup σ ^ 2 > 0`.
  intro φ₀ hφ₀ x
  obtain @⟨ζ, f, h_ample_B', hf⟩ := hφ₀
  have h_ample' : IsAmpleType (B + -B') (χ * ζ⁻¹) := h_ample.add_neg h_ample_B' h_pos
  obtain ⟨g, hg, hg0⟩ := h_ample'.exists_mem_thetaSpace_ne_zero
  have hσ_pos : 0 < iSup ((B + -B').sizeAt v g) := h_ample'.thetaNorm_pos hg hg0
  set φ : torsionPoints L → ℝ≥0 := B'.sizeAt v f
  set σ : torsionPoints L → ℝ≥0 := (B + -B').sizeAt v g
  set S : ℝ≥0 := ⨆ z, φ z * φ (z + w)
  refine le_of_mul_le_mul_right ?_ (pow_pos hσ_pos 2)
  calc φ x ^ 2 * iSup σ ^ 2 = φ x ^ 2 * ⨆ s, σ s ^ 2 := by rw [iSup_pow]
    _ ≤ C * (S * iSup σ ^ 2) :=
      mul_iSup_le fun s ↦ sizeAt_sq_mul_sizeAt_sq_le x s h_ample h_ample_B' h_ample' hf hg h_shift
    _ = C * S * iSup σ ^ 2 := (mul_assoc C S _).symm

omit [IsFullRankLattice L] in
/-- Let (L, B, χ) satisfy `New.ThetaTori.IsAmpleType`. For every form A and all large enough m,
m ≠ 0 and the Riemann form of m • B − A is positive. -/
lemma IsAmpleType.eventually_isPosRiemann_smul_sub (h_ample : IsAmpleType B χ) (A : LatticeForm L) :
    ∀ᶠ m : ℕ in atTop, m ≠ 0 ∧ IsPosRiemann (m • B + -A) := by
  have hpos : B.HasPositiveRiemannForm :=
    ContinuousLinearMap.hasPositiveRiemannForm_iff.mpr fun u hu ↦ by
      simpa [ContinuousLinearMap.riemannForm_apply, riemannForm_def] using
        h_ample.isPosRiemann.riemannForm_pos u hu
  filter_upwards [hpos.eventually_nsmul_sub A] with m ⟨hm0, hm⟩
  exact ⟨hm0, ⟨fun u hu ↦ by
    simpa [ContinuousLinearMap.riemannForm_apply, riemannForm_def, sub_eq_add_neg] using
      ContinuousLinearMap.hasPositiveRiemannForm_iff.mp hm u hu⟩⟩

end New.ThetaTori

end
