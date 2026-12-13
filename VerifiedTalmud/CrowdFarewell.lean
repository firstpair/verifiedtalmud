import VerifiedTalmud.Catalog

namespace Talmud.CrowdFarewell
open Catalog
set_option autoImplicit false

def farewell (p : Person) (b e : Prop) := p=«rabbi-akiva» ∧ (b ∨ e)

theorem crowd (b e : Prop) : (farewell «rabbi-akiva» b e ∧ ¬b) ↔ e ∧ ¬b := by
  unfold farewell at *
  grind

theorem transition (b e : Prop) (h : farewell «rabbi-akiva» b e) (v : ¬farewell «rabbi-akiva» b False) : e ∧ ¬b ∧ farewell «rabbi-akiva» True False := by
  unfold farewell at *
  grind

end Talmud.CrowdFarewell
