import VerifiedTalmud.Catalog

namespace Talmud.TornCorner
open Catalog
set_option autoImplicit false

/-! Distances in common discrete units. No conversion of a joint to
fingerbreadths is imposed. The upper cutoff is the first disallowed
value. Samma's question is a proposed check, not a final ruling. -/
def checkAt (speaker : Person) (joint bound initial loss : Nat) :=
  initial < bound ∧
  ((speaker = «rav-sama» ∧ joint ≤ initial - loss) ∨
    (speaker = «ravina-(i)» ∧ joint ≤ initial))

theorem exact_objection (j b i d : Nat) (pos : 0 < j) :
    (checkAt «ravina-(i)» j b i d ∧ ¬checkAt «rav-sama» j b i d) ↔
    j ≤ i ∧ i < b ∧ i-j < d := by
  simp [checkAt,show «rav-sama» ≠ «ravina-(i)» by decide,
    show «ravina-(i)» ≠ «rav-sama» by decide]
  omega

theorem question_stronger (j b i d : Nat) (h : checkAt «rav-sama» j b i d) :
    checkAt «ravina-(i)» j b i d := by
  simp [checkAt,show «rav-sama» ≠ «ravina-(i)» by decide] at h
  exact ⟨h.1,Or.inr ⟨rfl,by omega⟩⟩

theorem indistinguishable (j b n : Nat) (h : n < j) (k : j < b) :
    ∃ i d, i - d = n ∧ checkAt «ravina-(i)» j b i d ∧
      ¬checkAt «ravina-(i)» j b n 0 := by
  refine ⟨j,j-n,by omega,?_,?_⟩ <;>
    simp [checkAt,show «ravina-(i)» ≠ «rav-sama» by decide] <;> omega

theorem independent_limits (j b : Nat) (p : 0 < j) (h : j < b) :
    (∃ i, i < b ∧ ¬j ≤ i) ∧ (∃ i, j ≤ i ∧ ¬i < b) ∧
    (∃ i, j ≤ i ∧ i < b) := by
  exact ⟨⟨0,by omega⟩,⟨b,by omega⟩,⟨j,by omega⟩⟩

end Talmud.TornCorner
