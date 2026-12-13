import VerifiedTalmud.Catalog

namespace Talmud.LivingBond
open Catalog
set_option autoImplicit false

def mother (p : Person) (b d : Prop) := p=«rav» ∧ ¬b ∧ d

theorem missing (b d : Prop) : ¬b ∧ ¬mother «rav» b d ↔ ¬b ∧ ¬d := by
  unfold mother at *
  grind

theorem contrast (b d : Prop) : (mother «rav» b d ↔ mother «rav» b (¬d)) ↔ b := by
  unfold mother at *
  grind

end Talmud.LivingBond
