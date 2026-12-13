import VerifiedTalmud.Catalog

namespace Talmud.AgentHearing
open Catalog
set_option autoImplicit false

def resolution (p : Person) (a r b : Prop) := p=«rav» ∧ ((a ∧ ¬b → r) ∧ ¬r)

theorem presence (a r b : Prop) (x : resolution «rav» a r b) (k : a) : b ∧ ¬resolution «rav» a r False := by
  unfold resolution at *
  grind

theorem limited (a b : Prop) : (resolution «rav» a False b ↔ (a → b)) ∧ ¬resolution «rav» a True b := by
  unfold resolution at *
  grind

end Talmud.AgentHearing
