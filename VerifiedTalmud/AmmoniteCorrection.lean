import VerifiedTalmud.Catalog

namespace Talmud.AmmoniteCorrection
open Catalog
set_option autoImplicit false

def reading (p : Person) (a b : Prop) := p=«rabbi-zakkai» ∧ a ∧ ¬b ∨ p=«rabbi-yochanan-b-napacha» ∧ a ∧ b

theorem change (a b u v : Prop) (h : reading «rabbi-zakkai» a b) (k : reading «rabbi-yochanan-b-napacha» u v) : (a ↔ u) ∧ (b ↔ ¬v) := by
  have distinct : «rabbi-zakkai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold reading at *
  grind

theorem test (a b : Prop) (h : reading «rabbi-zakkai» a b ∨ reading «rabbi-yochanan-b-napacha» a b) : (b ↔ reading «rabbi-yochanan-b-napacha» a b) ∧ ¬(b ∧ ¬a) := by
  have distinct : «rabbi-zakkai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold reading at *
  grind

end Talmud.AmmoniteCorrection
