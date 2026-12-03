module

import TauCeti.RingTheory.Idempotents.Radical
public import Lib.Speed

/-!
# The unipotent radical attached to an idempotent matrix

For an idempotent matrix `ε`, the matrices `1 + ε Y (1 - ε)` form the unipotent radical of the
parabolic subgroup that keeps the image of `ε`. If a polynomial in `g` is a projection onto the
image of `ε`, then every translate of `g` by the radical is conjugate to `g` under the radical
(`semiconjBy_radicalHom_aeval_sub`).
-/

@[expose] public section

open Matrix Polynomial Multiplicative

namespace New

section UpperBlocks

variable {n k : Type*} [Fintype n] [CommSemiring k] {ε : Matrix n n k}

variable (ε) in
/-- The upper right blocks with respect to `ε`: the matrices `Z` with `ε Z = Z` and `Z ε = 0`. For
an idempotent `ε` these are the maps that kill the image of `ε` and send everything into it. -/
def upperBlocks : Submodule k (Matrix n n k) :=
  LinearMap.eqLocus (LinearMap.mulLeft k ε) .id ⊓ LinearMap.ker (LinearMap.mulRight k ε)

/-- A matrix `Z` lies in `upperBlocks ε` if and only if `ε * Z = Z` and
`Z * ε = 0`. -/
lemma mem_upperBlocks_iff {Z : Matrix n n k} :
    Z ∈ upperBlocks ε ↔ ε * Z = Z ∧ Z * ε = 0 :=
  Iff.rfl

/-- An upper right block `Y` (that is, `ε Y = Y` and `Y ε = 0`) satisfies `Y Z = 0` for every matrix
`Z` with `ε Z = Z`. -/
lemma mul_eq_zero_of_mem_upperBlocks {Y Z : Matrix n n k} (hY : Y ∈ upperBlocks ε)
    (hZ : ε * Z = Z) : Y * Z = 0 := by
  rw [← hZ, ← mul_assoc, (mem_upperBlocks_iff.mp hY).2, zero_mul]

/-- The upper right blocks, the matrices `Z` with `ε Z = Z` and `Z ε = 0`, are stable under left
multiplication by a matrix `g` with `ε g ε = g ε` (for an idempotent `ε`: `g` keeps the image of
`ε`). -/
lemma mul_mem_upperBlocks_left {g Z : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hZ : Z ∈ upperBlocks ε) : g * Z ∈ upperBlocks ε := by
  obtain ⟨hεZ, hZε⟩ := mem_upperBlocks_iff.mp hZ
  exact mem_upperBlocks_iff.mpr ⟨by rw [← hεZ, ← mul_assoc g, ← mul_assoc, hg],
    by rw [mul_assoc, hZε, mul_zero]⟩

/-- The upper right blocks, the matrices `Z` with `ε Z = Z` and `Z ε = 0`, are stable under right
multiplication by a matrix `g` with `ε g ε = g ε`. -/
lemma mul_mem_upperBlocks_right {g Z : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hZ : Z ∈ upperBlocks ε) : Z * g ∈ upperBlocks ε := by
  obtain ⟨hεZ, -⟩ := mem_upperBlocks_iff.mp hZ
  exact mem_upperBlocks_iff.mpr
    ⟨by rw [← mul_assoc, hεZ], by rw [mul_assoc, mul_eq_zero_of_mem_upperBlocks hZ hg]⟩

end UpperBlocks

variable {n k : Type*} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k}

section RadicalHom

variable (hε : IsIdempotentElem ε)
include hε

lemma mul_mul_one_sub_mem_upperBlocks (Y : Matrix n n k) :
    ε * Y * (1 - ε) ∈ upperBlocks ε :=
  TauCeti.mem_upperBlocks_iff.mp (hε.mul_mul_one_sub_mem_upperBlocks (k := k) Y)

/-- The homomorphism `Y ↦ 1 + ε Y (1 - ε)` from the additive group of matrices to `GL n k`. Its
image is the unipotent radical of the parabolic subgroup that keeps the image of the idempotent
`ε`. -/
noncomputable def radicalHom :
    Multiplicative (Matrix n n k) →* GL n k :=
  MonoidHom.toHomUnits
    { toFun Y := 1 + ε * Y.toAdd * (1 - ε)
      map_one' := by rw [toAdd_one, mul_zero, zero_mul, add_zero]
      map_mul' Y Z := by
        have h_zero : ε * Y.toAdd * (1 - ε) * (ε * Z.toAdd * (1 - ε)) = 0 :=
          mul_eq_zero_of_mem_upperBlocks (mul_mul_one_sub_mem_upperBlocks hε Y.toAdd)
            (mem_upperBlocks_iff.mp (mul_mul_one_sub_mem_upperBlocks hε Z.toAdd)).1
        rw [toAdd_mul]
        linear_combination (norm := noncomm_ring) -h_zero }

lemma coe_radicalHom (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) = 1 + ε * Y.toAdd * (1 - ε) := rfl

private lemma radicalHom_eq : radicalHom hε = hε.radicalHom :=
  MonoidHom.ext fun Y ↦ Units.ext (by rw [coe_radicalHom, hε.coe_radicalHom])

/-- If `ε Z = Z` and `Z ε = 0`, that is, if `Z` is an upper right block, then the matrix
`1 + ε Z (1 - ε)` of `radicalHom` is `1 + Z`. -/
lemma coe_radicalHom_of_mem {Z : Matrix n n k}
    (hZ : Z ∈ upperBlocks ε) : (radicalHom hε (ofAdd Z) : Matrix n n k) = 1 + Z := by
  rw [radicalHom_eq]
  exact hε.coe_radicalHom_of_mem (k := k) (TauCeti.mem_upperBlocks_iff.mpr hZ)

/-- The elements `1 + ε Y (1 - ε)` of the radical fix the image of `ε` pointwise. -/
lemma coe_radicalHom_mul_idempotent (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) * ε = ε := by
  rw [radicalHom_eq]
  exact hε.coe_radicalHom_mul_self Y

end RadicalHom

/-- Over a topological ring, the map `Y ↦ 1 + ε Y (1 - ε)` into `GL n k` is continuous. -/
lemma continuous_radicalHom [TopologicalSpace k] [IsTopologicalRing k] (hε : IsIdempotentElem ε) :
    Continuous (radicalHom hε) := by
  rw [radicalHom_eq]
  exact hε.continuous_radicalHom

/-- Let `ε` be idempotent, let `p(g)` be a projection onto its image (`ε p(g) = p(g)` and
`p(g) ε = ε`), and let `x = u g u'` with `u, u'` in the image of `radicalHom`, the group of the
matrices `1 + ε Y (1 - ε)`. Then the element of that group with parameter `D = p(x) - p(g)`
conjugates `x` to `g`. -/
lemma semiconjBy_radicalHom_aeval_sub (hε : IsIdempotentElem ε) {g x : GL n k} {p : k[X]}
    (h_range : ε * aeval (g : Matrix n n k) p = aeval (g : Matrix n n k) p)
    (h_fix : aeval (g : Matrix n n k) p * ε = ε)
    (Y Z : Multiplicative (Matrix n n k)) (hx : x = radicalHom hε Y * g * radicalHom hε Z) :
    SemiconjBy (radicalHom hε (ofAdd (aeval (x : Matrix n n k) p - aeval (g : Matrix n n k) p)))
      x g := by
  rw [radicalHom_eq] at hx ⊢
  exact hε.semiconjBy_radicalHom_aeval_sub h_range h_fix Y Z hx

end New
