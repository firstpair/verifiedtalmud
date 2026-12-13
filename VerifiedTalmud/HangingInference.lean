import VerifiedTalmud.Catalog

namespace Talmud.HangingInference
open Catalog
set_option autoImplicit false

def compatible (p q : Person) (a s d : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ q=«rabbi-yehoshua-b-hananyah» ∧ s ∧ (¬a ∨ d)

theorem ambiguity (d : Prop) : (compatible «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» True True d ∧ compatible «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» False True d) ↔ d := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold compatible at *
  grind

theorem necessity (a s d : Prop) (x : compatible «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» a s d) : (¬d → ¬a) ∧ (a → d) ∧ (¬compatible «rabbi-eliezer-b-hyrcanus» «rabbi-yehoshua-b-hananyah» (¬a) s d ↔ ¬d) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold compatible at *
  grind

end Talmud.HangingInference
