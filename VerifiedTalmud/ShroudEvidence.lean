import VerifiedTalmud.Catalog

namespace Talmud.ShroudEvidence
open Catalog
set_option autoImplicit false

def use (p : Person) (e b : Prop) := p=«rabbi-yannai» ∧ e ∧ ¬b ∨ p=«rabbi-yochanan-b-napacha» ∧ e

theorem burial (e b : Prop) : (use «rabbi-yochanan-b-napacha» e b ∧ ¬use «rabbi-yannai» e b) ↔ e ∧ b := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold use at *
  grind

theorem temporary (e b : Prop) (h : use «rabbi-yannai» e b) : use «rabbi-yochanan-b-napacha» e b ∧ ¬b := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold use at *
  grind

end Talmud.ShroudEvidence
