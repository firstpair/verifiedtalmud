import VerifiedTalmud.Catalog

namespace Talmud.ContrastingDecisions
open Catalog
set_option autoImplicit false

def judgments (p : Person) (a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a → ¬b) ∧ (¬a → b))

theorem opposite (a b : Prop) (h : judgments «rabbi-yochanan-b-napacha» a b) : (b ↔ ¬a) ∧ (a ∨ b) := by
  unfold judgments at *
  grind

theorem comparison (a b c d : Prop) (h : judgments «rabbi-yochanan-b-napacha» a b) (k : judgments «rabbi-yochanan-b-napacha» c d) : (a ↔ c) ↔ (b ↔ d) := by
  unfold judgments at *
  grind

end Talmud.ContrastingDecisions
