import VerifiedTalmud.Catalog

namespace Talmud.WineCredibility
open Catalog
set_option autoImplicit false

def report (p : Person) (s j t : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((s ∧ ¬j → t) ∧ (¬s ∧ j → ¬t))

theorem region (s j t : Prop) (x : report «rabbi-yehoshua-b-levi» s j t) (q : ¬(s ↔ j)) : (t ↔ s) ∧ (t ↔ ¬j) := by
  unfold report at *
  grind

theorem localCase (s j : Prop) : (report «rabbi-yehoshua-b-levi» s j True ∧ report «rabbi-yehoshua-b-levi» s j False) ↔ (s ↔ j) := by
  unfold report at *
  grind

end Talmud.WineCredibility
