module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.PoincareMap
public import New.UpperBound.Seesaw.EdgePairEvaluation
public import Lib.Weil.Periods.BesselIntegral
public import Lib.Weil.Periods.Equivariant
import Lib.General.Measure.IntegralOperators

/-!
# The Poincaré map

The Poincaré map `𝒫 = D.poincareAt g t : 𝒜(X₀) → 𝒜(Y₀)` sends a source form `φ` to the form that
represents the Bessel period of `φ` in the Petersson inner product.

Notions from other files:
* `V.Form e`: the automorphic forms of archimedean type `e` on the adelic unitary group
  `G E s = GInf E s × Gf E n` of `V`; `V.quotMeasure` integrates over the quotient by the rational
  points, and `HasLevel z J` says that `z` is right invariant under `J ⊆ Gf E n`.
* `D.SourceForm` is the space `𝒜(X₀)` of algebraic forms on the definite unitary group of `X₀`,
  with values in a Weyl module and of level `D.levelX 0`. `D.principalForms (D.spaceY 0)` is the
  space `𝒜(Y₀)` of forms on the group `G₀` of `Y₀` whose archimedean type is the discrete series of
  doubled parameter `D.paramW` and whose level is `J_M = D.chosenLevel`, the group of integral
  finite adelic points that reduce to `1` at every prime divisor of `D.piM`.
* `Y.besselGroup` is the adelic Bessel subgroup `R(𝔸)` of a grading `Y`, and `Y.besselMeasure`
  integrates over `[R] = R(F) \ R(𝔸)`. For `Y = D.gradingY 0` the group is written `R₀`.
* `Y.sourceFn t φ` is the function `𝒲_φ (u h) = ψ_U (u) · t (ρ (h_∞⁻¹) φ (h_f))` on `R(𝔸)`. Here
  `u` is unipotent, `h` lies in the unitary group of `X`, `ψ_U` is the generic character,
  `ρ = conjWeylRep` is the action on the values of `φ`, and `t` is a linear form on these values.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

@[expose] public section

open MeasureTheory ComplexConjugate
noncomputable section
namespace New

namespace Grading
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

/-- Let `W` be an equivariant function on `R(𝔸)`: it is continuous and left invariant under `R(F)`,
and `W (u r) = ψ_U (u) W (r)` for `u` in the subgroup `U^{≥2}(𝔸)` of elements for which `u - 1`
raises the grading by at least `2`. Let `y` be an automorphic function on the unitary group `G E ε`
of `V`, and let `x` be a point of `G E ε`. Then `r ↦ W r * y (r * x)` is integrable over
`[R] = R(F) \ R(𝔸)`, because it is continuous on a compact quotient. -/
lemma IsEquivariant.integrable_mul {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    {y : G E ε → ℂ} (hy : V.IsAutomorphic y) (x : G E ε) :
    Integrable (fun r : Y.besselGroup ↦ W r * y (r.val * x)) Y.besselMeasure := by
  refine integrable_of_isCocompact Y.isCocompact_ratBessel
    (hW.continuous.mul (hy.continuous.comp (by fun_prop))) fun γ hγ r ↦ ?_
  have h_rat : γ.val ∈ V.Γ := (Subgroup.mem_subgroupOf.1 hγ).1
  rw [hW.rat_mul γ h_rat, Subgroup.coe_mul, mul_assoc, hy.rat_mul γ h_rat]

end Grading

namespace Data
variable {P : Parameters} (D : Data P) (g : GInf D.E (D.signsY 0))
  (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)

/-- For a source form `φ` on `X₀`, the function `𝒲_φ = sourceFn t φ` on the Bessel group `R₀(𝔸)`
of `D.gradingY 0` is continuous, left invariant under the rational points, and transforms by the
generic character under the unipotent part. -/
lemma isEquivariant_sourceFn (φ : D.SourceForm) :
    (D.gradingY 0).IsEquivariant ((D.gradingY 0).sourceFn t φ.val) :=
  (D.gradingY 0).isEquivariant_sourceFn (odd_two_mul_add_one D.ϱ) t φ.val

/-- Restriction of a form on `G₀` along the archimedean right translate `r ↦ r (g, 1)` of the
Bessel subgroup `R₀(𝔸)`. -/
def besselEval :
    (D.spaceY 0).Form (typeKernel D.paramW (D.signsY 0)) →ₗ[ℂ]
      ((D.gradingY 0).besselGroup → ℂ) where
  toFun y r := y (r.val * (g, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear map sending a source form `φ` to its equivariant function `𝒲_φ = sourceFn t φ` on
`R₀(𝔸)`. -/
def besselSource : D.SourceForm →ₗ[ℂ] ((D.gradingY 0).besselGroup → ℂ) where
  toFun φ := (D.gradingY 0).sourceFn t φ.val
  map_add' φ ψ := funext fun r ↦ by simp [Grading.sourceFn_add]
  map_smul' c φ := funext fun r ↦ by simp [Grading.sourceFn_smul]

/-- The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form
`t`: the form `𝒫 φ` represents the Bessel period of `φ`. The measure on `[R₀]` is `besselMeasure`;
another Haar measure on `R₀(𝔸)` would multiply `𝒫` by a positive constant, which can be absorbed
in `t`. -/
def poincareAt (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  TauCeti.poincareMapOfPeriod (μ := (D.gradingY 0).besselMeasure)
    ((D.besselEval g).comp (D.principalForms (D.spaceY 0)).subtype)
    (D.besselSource t)
    fun φ y ↦ (D.isEquivariant_sourceFn t φ).integrable_mul
      y.val.property.toIsAutomorphic.conj (g, 1)

/-- The defining property of the Poincaré map `𝒫 = D.poincareAt g t`. Let `g` be an archimedean
point of the unitary group `G₀` of `Y₀`, let `φ` be a source form and `t` a linear form on the Weyl
module `ρ = conjWeylRep` of its values. Let `y` be a form on `G₀` of level `D.chosenLevel` whose
archimedean type is the discrete series of doubled parameter `D.paramW`. Then the Petersson product
`⟨y, 𝒫 φ⟩` is the Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`. -/
theorem inner_poincareAt (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
    inner ℂ y (D.poincareAt g t φ) =
      ∫ r : (D.gradingY 0).besselGroup,
        (D.gradingY 0).sourceFn t φ.val r * conj (y.val (r.val * (g, 1)))
        ∂(D.gradingY 0).besselMeasure :=
  TauCeti.inner_poincareMapOfPeriod (μ := (D.gradingY 0).besselMeasure)
    ((D.besselEval g).comp (D.principalForms (D.spaceY 0)).subtype)
    (D.besselSource t) _ φ y

/-- Let `z` be a form on `G₀`, right invariant under `J`, whose archimedean type is conjugate to
that of the values of `𝒫 = D.poincareAt g t`. Then `[J_M : J ∩ J_M] ∫_{[G₀]} z · 𝒫 φ` is the sum
over representatives `γ` of `J_M / (J ∩ J_M)` of `∫_{[R₀]} 𝒲_φ (r) z (r g γ) dr`. -/
theorem integral_mul_poincareAt (φ : D.SourceForm)
    {J : Subgroup (Gf D.E (D.Y 0))}
    [Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel)]
    (z : (D.spaceY 0).Form (star (typeKernel (D.paramY 0) (D.signsY 0))))
    (hz_level : HasLevel z J) :
    J.relIndex D.chosenLevel *
        ∫ x : New.G D.E (D.signsY 0), z x * (D.poincareAt g t φ).val x ∂(D.spaceY 0).quotMeasure =
      ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
        ∫ r : (D.gradingY 0).besselGroup,
          (D.gradingY 0).sourceFn t φ.val r * z (r.val * (g, q.out.val))
          ∂(D.gradingY 0).besselMeasure := by
  let ρ : Representation ℂ D.chosenLevel ((D.spaceY 0).Form (typeKernel D.paramW (D.signsY 0))) :=
    ((D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0))).comp D.chosenLevel.subtype
  have h_inv : ρ.invariants = D.principalForms (D.spaceY 0) := by
    ext y
    simp only [ρ, Representation.mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subtype.forall, mem_levelSpace, MonoidHom.comp_apply, MonoidHom.one_apply, one_smul,
      chosenLevel]
    exact Iff.rfl
  have : FiniteDimensional ℂ ρ.invariants := by
    have : Module.Finite ℂ (D.principalForms (D.spaceY 0)) :=
      inferInstanceAs (FiniteDimensional ℂ (D.principalForms (D.spaceY 0)))
    exact Module.Finite.equiv (LinearEquiv.ofEq _ _ h_inv).symm
  -- Right translation preserves the Petersson inner product.
  have hρ (k : D.chosenLevel) (x y : (D.spaceY 0).Form (typeKernel D.paramW (D.signsY 0))) :
      inner ℂ (ρ k x) (ρ k y) = inner ℂ x y := by
    have h_aut : (D.spaceY 0).IsAutomorphic fun w ↦ conj (x w) * y w :=
      x.property.toIsAutomorphic.conj.map₂ y.property.toIsAutomorphic (· * ·) (by fun_prop)
    exact (Space.integral_comp_mul_right (1, (k : Gf D.E (D.Y 0)))
      h_aut.rat_mul h_aut.continuous).1
  have h_int (ψ : D.SourceForm) (y : ρ.invariants) : Integrable
      (fun r : (D.gradingY 0).besselGroup ↦
        D.besselSource t ψ r * conj (((D.besselEval g).comp ρ.invariants.subtype) y r))
      (D.gradingY 0).besselMeasure :=
    (D.isEquivariant_sourceFn t ψ).integrable_mul y.val.property.toIsAutomorphic.conj (g, 1)
  -- The Poincaré map on `ρ.invariants` agrees with `D.poincareAt g t` in the ambient form space.
  have hP : (TauCeti.poincareMapOfPeriod (μ := (D.gradingY 0).besselMeasure)
      ((D.besselEval g).comp ρ.invariants.subtype) (D.besselSource t) h_int φ).val =
      (D.poincareAt g t φ).val := by
    let P' : ρ.invariants := ⟨(D.poincareAt g t φ).val, h_inv.symm ▸ (D.poincareAt g t φ).property⟩
    refine congrArg Subtype.val (ext_inner_left ℂ (y := P') fun y : ρ.invariants ↦ ?_)
    have h1 := TauCeti.inner_poincareMapOfPeriod (μ := (D.gradingY 0).besselMeasure)
      ((D.besselEval g).comp ρ.invariants.subtype) (D.besselSource t) h_int φ y
    have h2 := D.inner_poincareAt g t φ ⟨y.val, h_inv ▸ y.property⟩
    exact h1.trans h2.symm
  -- Apply the finite-level unfolding theorem to `conj z`, which is fixed by `J ∩ D.chosenLevel`.
  let v : Representation.invariants (ρ.comp (J.subgroupOf D.chosenLevel).subtype) :=
    ⟨conjForm (star_star _).symm z, (Representation.mem_invariants _ _).2 fun k ↦
      Subtype.ext (funext fun x ↦ congrArg star (hz_level k.val.val k.property x))⟩
  have h_eval (q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel) (r : (D.gradingY 0).besselGroup) :
      conj (D.besselEval g (ρ q.out v) r) = z (r.val * (g, q.out.val)) := by
    change conj (conj (z (r.val * (g, 1) * (1, q.out.val)))) = _
    simp only [Complex.conj_conj, mul_assoc, Prod.mk_mul_mk, mul_one, one_mul]
  have h_unfold := Representation.index_mul_inner_poincareMapOfPeriod_eq_sum
    (μ := (D.gradingY 0).besselMeasure) ρ hρ (D.besselEval g) (D.besselSource t) h_int
    (J.subgroupOf D.chosenLevel) Quotient.out Quotient.out_eq φ v fun q ↦ by
      simpa only [besselSource, LinearMap.coe_mk, AddHom.coe_mk, h_eval] using
        (D.isEquivariant_sourceFn t φ).integrable_mul z.property.toIsAutomorphic (g, q.out.val)
  have h_inner : inner ℂ (v : (D.spaceY 0).Form (typeKernel D.paramW (D.signsY 0)))
      (D.poincareAt g t φ).val =
      ∫ x : New.G D.E (D.signsY 0), z x * (D.poincareAt g t φ).val x
        ∂(D.spaceY 0).quotMeasure := by
    change ∫ x, conj (conj (z x)) * (D.poincareAt g t φ).val x ∂(D.spaceY 0).quotMeasure = _
    simp only [Complex.conj_conj]
  rw [hP, h_inner] at h_unfold
  simpa only [Subgroup.relIndex, besselSource, LinearMap.coe_mk, AddHom.coe_mk, h_eval] using
    h_unfold

end Data

end New

end
