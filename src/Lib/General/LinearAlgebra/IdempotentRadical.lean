module

public import TauCeti.RingTheory.Idempotents.Radical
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

variable {n k : Type*} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k}

section RadicalHom

variable (hε : IsIdempotentElem ε)
include hε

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
          TauCeti.mul_eq_zero_of_mem_upperBlocks
            (hε.mul_mul_one_sub_mem_upperBlocks (k := k) Y.toAdd)
            (TauCeti.mem_upperBlocks_iff.mp (hε.mul_mul_one_sub_mem_upperBlocks (k := k) Z.toAdd)).1
        rw [toAdd_mul]
        linear_combination (norm := noncomm_ring) -h_zero }

lemma coe_radicalHom (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) = 1 + ε * Y.toAdd * (1 - ε) := rfl

private lemma radicalHom_eq : radicalHom hε = hε.radicalHom :=
  MonoidHom.ext fun Y ↦ Units.ext (by rw [coe_radicalHom, hε.coe_radicalHom])

/-- If `ε Z = Z` and `Z ε = 0`, that is, if `Z` is an upper right block, then the matrix
`1 + ε Z (1 - ε)` of `radicalHom` is `1 + Z`. -/
lemma coe_radicalHom_of_mem {Z : Matrix n n k}
    (hZ : Z ∈ TauCeti.upperBlocks k ε) : (radicalHom hε (ofAdd Z) : Matrix n n k) = 1 + Z := by
  rw [radicalHom_eq]
  exact hε.coe_radicalHom_of_mem (k := k) hZ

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
