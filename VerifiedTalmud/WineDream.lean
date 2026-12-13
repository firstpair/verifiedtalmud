import VerifiedTalmud.Catalog

namespace Talmud.WineDream
open Catalog
set_option autoImplicit false

def wine (p : Person) (s g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s → g) ∧ (¬s → ¬g))

theorem recover (s g : Prop) (h : wine «rabbi-yochanan-b-napacha» s g) : (g → s) ∧ (¬g → ¬s) := by
  unfold wine at *
  grind

theorem uniform : ¬∃ g : Prop, wine «rabbi-yochanan-b-napacha» True g ∧ wine «rabbi-yochanan-b-napacha» False g := by
  unfold wine at *
  grind

end Talmud.WineDream
