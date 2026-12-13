import VerifiedTalmud.Catalog

namespace Talmud.NestedDilemma
open Catalog
set_option autoImplicit false

/- True means descent. Model the two proposed reversals, not final rulings. -/
def reversal (p : Person) (regular special : Prop) :=
  (p = «rabbah-b-nachmani» ∧ regular ∧ ¬special) ∨
  (p = «rav-yosef-b-chiyya» ∧ ¬regular ∧ special)

theorem opposite (p : Person) (a b : Prop) (h : reversal p a b) :
    b ↔ ¬a := by unfold reversal at h; grind

theorem alternatives :
    reversal «rabbah-b-nachmani» True False ∧
    reversal «rav-yosef-b-chiyya» False True ∧
    ¬∃ answer, ∀ p r s, reversal p r s → (s ↔ answer) := by
  refine ⟨.inl ⟨rfl,trivial,id⟩,.inr ⟨rfl,id,trivial⟩,?_⟩
  rintro ⟨a,h⟩
  exact (h «rabbah-b-nachmani» True False (.inl ⟨rfl,trivial,id⟩)).mpr
    ((h «rav-yosef-b-chiyya» False True (.inr ⟨rfl,id,trivial⟩)).mp trivial)

end Talmud.NestedDilemma
