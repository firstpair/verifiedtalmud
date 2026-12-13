import VerifiedTalmud.Catalog

namespace Talmud.ThirdPartyGift
open Catalog
set_option autoImplicit false

def gift (p : Person) (d t : Prop) := p=«rav-ashi» ∧ (d ∨ t)

theorem indirect (d t : Prop) (x : gift «rav-ashi» d t) : ¬d → t ∧ ¬gift «rav-ashi» d False := by
  unfold gift at *
  grind

theorem contrast (d : Prop) : gift «rav-ashi» d True ∧ ¬gift «rav-ashi» d False ↔ ¬d := by
  unfold gift at *
  grind

end Talmud.ThirdPartyGift
