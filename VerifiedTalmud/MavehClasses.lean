import VerifiedTalmud.Catalog

namespace Talmud.MavehClasses
open Catalog
set_option autoImplicit false

def contrast (p : Person) (a s : Prop) := p=«rav» ∧ (¬(a ↔ s))

theorem awake (a s : Prop) (x : a ∧ s) : ¬ contrast «rav» a s ∧ ¬ contrast «rav» s a := by
  unfold contrast at *
  grind

theorem necessary (a s : Prop) (x : a) : contrast «rav» a s ↔ ¬s := by
  unfold contrast at *
  grind

end Talmud.MavehClasses
