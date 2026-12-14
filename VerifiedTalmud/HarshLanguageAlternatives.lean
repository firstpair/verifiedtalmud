import VerifiedTalmud.Catalog

namespace Talmud.HarshLanguageAlternatives
open Catalog
set_option autoImplicit false

def assignment (p : Person) (j t : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (j ↔ ¬t)

theorem unordered (j t : Prop) (x : assignment «rabbi-yehudah-b-ilai» j t) : assignment «rabbi-yehudah-b-ilai» t j ∧ ¬(assignment «rabbi-yehudah-b-ilai» j j) := by
  unfold assignment at *
  grind

theorem test (j t : Prop) (x : assignment «rabbi-yehudah-b-ilai» j t) (d a : Prop) : (((j ∧ d) ∨ (¬j ∧ a)) ↔ ((t ∧ d) ∨ (¬t ∧ a))) ↔ (d ↔ a) := by
  unfold assignment at *
  grind

end Talmud.HarshLanguageAlternatives
