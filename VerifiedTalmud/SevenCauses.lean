import VerifiedTalmud.Catalog

namespace Talmud.SevenCauses
open Catalog
set_option autoImplicit false

def triggers (p : Person) (a b c d e f g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g)

theorem remaining (a b c d e f g : Prop) (h : triggers «rabbi-yochanan-b-napacha» a b c d e f g) (k : ¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e) : (¬f → g) ∧ (¬g → f) := by
  unfold triggers at *
  grind

theorem single (a b c d e f g : Prop) (h : triggers «rabbi-yochanan-b-napacha» a b c d e f g) : ¬triggers «rabbi-yochanan-b-napacha» False b c d e f g ↔ a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ ¬f ∧ ¬g := by
  unfold triggers at *
  grind

end Talmud.SevenCauses
