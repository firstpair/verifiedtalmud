import VerifiedTalmud.Catalog

namespace Talmud.ExpertAndElder
open Catalog
set_option autoImplicit false

def consult (p : Person) (d e v : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (d ∧ (v ↔ d ∧ e))

theorem question (d e v : Prop) (x : consult «rabbi-yehoshua-b-levi» d e v) : (v ↔ e) ∧ (¬v → ¬e) := by
  unfold consult at *
  grind

theorem expert (d : Prop) : (consult «rabbi-yehoshua-b-levi» d True True ∧ consult «rabbi-yehoshua-b-levi» d False False ↔ d) := by
  unfold consult at *
  grind

end Talmud.ExpertAndElder
