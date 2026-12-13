import VerifiedTalmud.Catalog

namespace Talmud.BasketConditions
open Catalog
set_option autoImplicit false

def covered (p : Person) (holyOne holyTwo : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (¬holyOne ∨ ¬holyTwo)

theorem unique_day (a b : Prop) :
    covered «rabbi-yehudah-b-ilai» a b ∧ (a ∨ b) ↔ (a ↔ ¬b) := by
  unfold covered
  grind

theorem need_both :
    ¬∃ first : Prop, ∀ a b : Prop, (a ↔ ¬b) → covered «rabbi-yehudah-b-ilai» a b → ((first ∧ ¬a) ∨ (¬first ∧ ¬b)) := by
  rintro ⟨first,f⟩
  have x := f True False (by simp) (by simp [covered])
  have y := f False True (by simp) (by simp [covered])
  grind

end Talmud.BasketConditions
