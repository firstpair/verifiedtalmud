import VerifiedTalmud.Catalog

namespace Talmud.SabbathChange
open Catalog
set_option autoImplicit false

def difficulty (p : Person) (f r : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (¬f ∨ r)

theorem counter (f r : Prop) : ¬ difficulty «rabbi-yehoshua-b-levi» f r ↔ f ∧ ¬r := by
  unfold difficulty at *
  grind

theorem both (r s : Prop) : (difficulty «rabbi-yehoshua-b-levi» True r ∧ difficulty «rabbi-yehoshua-b-levi» True s) ↔ r ∧ s := by
  unfold difficulty at *
  grind

end Talmud.SabbathChange
