import VerifiedTalmud.Catalog

namespace Talmud.FirstBier
open Catalog
set_option autoImplicit false

def passage (p : Person) (b d e : Nat) := p=«rav-chisda» ∧ (b≤d+e)

theorem enlarge (b d e : Nat) (h : passage «rav-chisda» b d e) (x : d<b) : 0<e ∧ b-d≤e := by
  unfold passage at *
  grind

theorem minimum (b d : Nat) (x : d<b) : passage «rav-chisda» b d (b-d) ∧ ¬passage «rav-chisda» b d (b-d-1) := by
  unfold passage at *
  grind

end Talmud.FirstBier
