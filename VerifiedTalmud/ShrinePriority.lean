import VerifiedTalmud.Catalog

namespace Talmud.ShrinePriority
open Catalog
set_option autoImplicit false

def barred (p : Person) (i h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i ∨ h)

theorem inherit (i h : Prop) (h₁ : ¬h) : barred «rabbi-yochanan-b-napacha» i h ↔ i := by
  unfold barred at *
  grind

theorem histories (i h : Prop) : (barred «rabbi-yochanan-b-napacha» i h ∧ ¬barred «rabbi-yochanan-b-napacha» False h) ↔ i ∧ ¬h := by
  unfold barred at *
  grind

end Talmud.ShrinePriority
