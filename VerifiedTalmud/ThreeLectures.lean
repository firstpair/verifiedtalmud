import VerifiedTalmud.Catalog

namespace Talmud.ThreeLectures
open Catalog
set_option autoImplicit false

def lecture (p : Person) (q : Person) := p=«rabbi-yehoshua-b-hananyah» ∧ q=«rabban-yochanan-b-zakkai» ∨ p=«rabbi-akiva» ∧ q=«rabbi-yehoshua-b-hananyah» ∨ p=«rabbi-hananyah-b-hakhinai» ∧ q=«rabbi-akiva»

theorem link : (∃ q, lecture «rabbi-hananyah-b-hakhinai» q ∧ lecture q «rabbi-yehoshua-b-hananyah») ∧ ¬ lecture «rabbi-hananyah-b-hakhinai» «rabbi-yehoshua-b-hananyah» := by
  refine ⟨⟨«rabbi-akiva», ?_⟩, ?_⟩ <;> unfold lecture <;> decide

theorem terminal : (¬∃ q, lecture q «rabbi-hananyah-b-hakhinai») ∧ (∃ q, lecture q «rabbi-akiva») := by
  constructor
  · rintro ⟨q,x⟩
    unfold lecture at x
    rcases x with ⟨_,x⟩|⟨_,x⟩|⟨_,x⟩ <;> revert x <;> decide
  · exact ⟨«rabbi-hananyah-b-hakhinai», by unfold lecture <;> decide⟩

end Talmud.ThreeLectures
