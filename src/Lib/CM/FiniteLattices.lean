module

import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Finite
public import Lib.CM.GoodReduction
import Lib.CM.Sigma.ThetaSections
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Finitely many CM lattices

* `New.CMLattice.finite_range_latticeModule`: for a prime `d ≡ 7 mod 8`, only finitely many lattices
  in `ℂ` underlie a CM lattice for `K = ℚ(√-d)`.
* `New.CMLattice.theta_eq_of_latticeModule_eq`: the theta function `θ` depends only on the lattice;
  in particular it does not depend on the representative `t` of the point of order two.
* `New.CMLattice.exists_norm_twistedTranslate_theta_le`: the values `(T_u θ)(0)` are bounded
  uniformly in the CM lattice and in `u`.

Each CM lattice is a multiple of one of finitely many ideals, and the scaling `℘''(t) = 2` fixes the
factor up to a fourth root of unity.

Notions from other files:
* `C : CMLattice d`: a lattice `C.Λ` in `ℂ` stable under `𝓞_K`, with a point `C.t` of order two
  modulo `C.Λ` such that neither `ω t` nor `ω̄ t` lies in `C.Λ` (`ω = quadGen d = (1 + √-d) / 2`),
  scaled so that `℘''(C.t) = 2`.
* `C.latticeModule`: the lattice `C.Λ` as an `𝓞_K`-submodule of `ℂ`.
* `QuadField.scaledIdeal d (u, 𝔞)`: the submodule `u 𝔞` of `ℂ`, for a fractional ideal `𝔞` of `K`.
* `C.twistedTranslate 1 u f`: the function `(T_u f)(z) = exp(-π (z ū + |u|² / 2) / C.area)
  f(z + u)`.
* `C.θ`: the translate `T_t σ` of the sigma function, normalised to `1` at `0`.

## Relation to the literature

Known result: lattices with complex multiplication by `𝓞_K` up to homothety correspond to the ideal
classes. Source: Silverman, Advanced topics in the arithmetic of elliptic curves, Chapter II.
-/

@[expose] public section

open PeriodPair

namespace New

namespace CMLattice

variable {d : ℕ} {C D : CMLattice d} [PrimeSevenModEight d]

/-- For a prime `d ≡ 7 mod 8`, only finitely many `𝓞_K`-submodules of `ℂ` are the lattice
`C.latticeModule` of a CM lattice `C` for `K = ℚ(√-d)`. -/
lemma finite_range_latticeModule :
    (Set.range fun C : CMLattice d ↦ C.latticeModule).Finite := by
  -- The underlying `ℤ`-lattices of normalised CM lattices form a finite set, and an
  -- `𝓞_K`-submodule of `ℂ` is determined by its underlying `ℤ`-submodule.
  have hω : TauCeti.cmOmega d = quadGen d := by rw [TauCeti.cmOmega_def, quadGen, mul_comm]
  refine ((PeriodPair.finite_lattices_isCMLattice PrimeSevenModEight.mod_eight
      (Fact.out : d.Prime).squarefree).subset ?_).of_finite_image
      (f := Submodule.restrictScalars ℤ) (Submodule.restrictScalars_injective ℤ _ _).injOn
  rintro _ ⟨_, ⟨C, rfl⟩, rfl⟩
  refine ⟨C.periodPair, C.t, C.a₁, ⟨⟨C.t_notMem, by simpa [two_mul] using C.two_t_mem,
    C.g₂_eq, C.a₁_sq⟩, ⟨fun hl ↦ hω ▸ C.mul_mem_of_quadInt quadGen_mem_quadInt hl,
    by simpa [two_mul] using C.two_t_mem, hω ▸ C.quadGen_mul_t_notMem.1,
    hω ▸ C.quadGen_mul_t_notMem.2⟩⟩, Submodule.ext fun _ ↦ Iff.rfl⟩

/-- Two CM lattices with the same underlying lattice have the same area of a period
parallelogram. -/
lemma area_eq_of_latticeModule_eq (h : C.latticeModule = D.latticeModule) : C.area = D.area := by
  obtain ⟨x, hx⟩ := D.exists_latticeModule_eq_scaledIdeal
  rw [QuadField.area_eq_of_eq_scaledIdeal hx, QuadField.area_eq_of_eq_scaledIdeal (h.trans hx)]

/-- The theta function `θ` of a CM lattice depends only on the underlying lattice. -/
lemma theta_eq_of_latticeModule_eq (h : C.latticeModule = D.latticeModule) : C.θ = D.θ := by
  -- Both are sections of degree one for `C`, which form a line, and both have value `1` at `0`.
  have h_isog : C.IsIsogeny D.periodPair 1 1 :=
    ⟨fun x _ ↦ show 1 * x ∈ D.latticeModule by rwa [one_mul, ← h],
      by simp [area_eq_of_latticeModule_eq h]⟩
  have hD : D.θ ∈ C.sections 1 := by
    simpa only [one_mul] using C.comp_mul_mem_sections h_isog D.theta_mem
  simpa only [D.theta_zero, one_smul] using (C.eq_smul_theta_of_mem_sections_one hD).symm

variable (d) in
/-- For a prime `d ≡ 7 mod 8`, the values `(T_u θ)(0) = exp(-π |u|² / (2 A)) θ(u)` are bounded
uniformly in the CM lattice `C` and in `u : ℂ`. Here `θ = C.θ` is the theta function of `C`,
`A = C.area`, and `T_u = C.twistedTranslate 1 u` is the twisted translation of degree one. -/
lemma exists_norm_twistedTranslate_theta_le :
    ∃ M : ℝ, ∀ (C : CMLattice d) (u : ℂ), ‖C.twistedTranslate 1 u C.θ 0‖ ≤ M := by
  -- For one lattice the modulus is continuous and periodic in `u`, so bounded; it depends only
  -- on the lattice, and there are finitely many.
  have : Finite (Set.range fun C : CMLattice d ↦ C.latticeModule) :=
    finite_range_latticeModule.to_subtype
  obtain ⟨M, hM⟩ := (isCompact_iUnion fun x : Set.range fun C : CMLattice d ↦ C.latticeModule ↦
    IsAppellHumbert.isCompact_range_norm_thetaShift x.property.choose.theta_mem).bddAbove
  refine ⟨M, fun C u ↦ ?_⟩
  let L : Set.range (fun D : CMLattice d ↦ D.latticeModule) :=
    ⟨C.latticeModule, Set.mem_range_self C⟩
  have hL : L.property.choose.latticeModule = C.latticeModule := L.property.choose_spec
  refine hM (Set.mem_iUnion.2 ⟨L, u, ?_⟩)
  simp [thetaShift_apply, hermitianForm_apply, theta_eq_of_latticeModule_eq hL,
    area_eq_of_latticeModule_eq hL]

end CMLattice

end New
