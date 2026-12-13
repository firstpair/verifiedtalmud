import VerifiedTalmud.Catalog

namespace Talmud.SackOnly
open Catalog
set_option autoImplicit false

def restricted (p : Person) (s : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (s)

theorem enlarge (s b c : Prop) : ((s ∨ b ∨ c) ∧ ¬ restricted «rabbi-yehoshua-b-levi» s) ↔ ¬s ∧ (b ∨ c) := by
  unfold restricted at *
  grind

theorem noWitness (s b c : Prop) (x : ¬b ∧ ¬c) : (restricted «rabbi-yehoshua-b-levi» s ↔ s ∨ b ∨ c) ∧ (¬ restricted «rabbi-yehoshua-b-levi» s ↔ ¬s) := by
  unfold restricted at *
  grind

end Talmud.SackOnly
