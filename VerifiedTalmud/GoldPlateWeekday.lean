import VerifiedTalmud.Catalog

namespace Talmud.GoldPlateWeekday
open Catalog
set_option autoImplicit false

def use (p : Person) (s g : Prop) := p=«rava» ∧ (¬s ∨ g)

theorem both (g : Prop) : (use «rava» True g ∧ use «rava» False g) ↔ g := by
  unfold use at *
  grind

theorem distinction (s g : Prop) (h : ¬use «rava» s g) : s ∧ ¬g ∧ use «rava» (¬s) g := by
  unfold use at *
  grind

end Talmud.GoldPlateWeekday
