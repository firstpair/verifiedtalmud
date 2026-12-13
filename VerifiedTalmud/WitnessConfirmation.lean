import VerifiedTalmud.Catalog

namespace Talmud.WitnessConfirmation
open Catalog
set_option autoImplicit false

def record (p : Person) (a b c : Prop) := p=«rabbi-yehoshua-b-korha» ∧ ((b → a) ∧ (c → a))

theorem explicit (a b c : Prop) (h : record «rabbi-yehoshua-b-korha» a b c) : (a ∨ b ∨ c ↔ a) ∧ (¬a → ¬b ∧ ¬c) := by
  unfold record at *
  grind

theorem independent (a b c : Prop) (h : record «rabbi-yehoshua-b-korha» a b c) (x : b ∨ c) : record «rabbi-yehoshua-b-korha» a True False ∧ record «rabbi-yehoshua-b-korha» a False True ∧ ¬record «rabbi-yehoshua-b-korha» False b c := by
  unfold record at *
  grind

end Talmud.WitnessConfirmation
