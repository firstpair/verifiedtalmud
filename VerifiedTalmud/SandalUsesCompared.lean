import VerifiedTalmud.Catalog

namespace Talmud.SandalUsesCompared
open Catalog
set_option autoImplicit false

def evidence (p : Person) (d h : Prop) := p=«rav» ∧ ¬d ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬h

theorem different (d h : Prop) : (evidence «rav» d h ∧ ¬evidence «rabbi-yochanan-b-napacha» d h) ↔ ¬d ∧ h := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold evidence at *
  grind

theorem same (d h : Prop) : (evidence «rav» d h ↔ evidence «rabbi-yochanan-b-napacha» d h) ↔ (d ↔ h) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold evidence at *
  grind

end Talmud.SandalUsesCompared
