import VerifiedTalmud.Catalog

namespace Talmud.NightLights
open Catalog
set_option autoImplicit false

def bless (p : Person) (d n : Prop) := p=«rav» ∧ n ∧ ¬d

theorem night (d n : Prop) (h : d → n) : ¬bless «rav» d n ↔ (d ↔ n) := by
  unfold bless at *
  grind

theorem addition (d n : Prop) (h : bless «rav» d n) (a : Prop) : ¬bless «rav» (d ∨ a) n ↔ a := by
  unfold bless at *
  grind

end Talmud.NightLights
