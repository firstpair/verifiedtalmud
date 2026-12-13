import VerifiedTalmud.Catalog

namespace Talmud.ImmersionUses
open Catalog
set_option autoImplicit false

def report (p : Person) (h t : Prop) := p=«rav» ∧ h ∧ ¬t ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬h ∧ ¬t

theorem common (h t : Prop) : (report «rav» h t ∨ report «rabbi-yochanan-b-napacha» h t) ↔ ¬t := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold report at *
  grind

theorem identify (p : Person) (h t : Prop) (a : report p h t) : (p=«rav» ↔ h) ∧ (p=«rabbi-yochanan-b-napacha» ↔ ¬h) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold report at *
  grind

end Talmud.ImmersionUses
