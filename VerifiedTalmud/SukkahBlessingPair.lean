import VerifiedTalmud.Catalog

namespace Talmud.SukkahBlessingPair
open Catalog
set_option autoImplicit false

def timing (p : Person) (a c : Nat) := p=«rav-ashi» ∧ (a≤1 ∧ a+c=2)

theorem both (a c : Nat) (x : timing «rav-ashi» a c) : c=2 ↔ a=0 := by
  unfold timing at *
  grind

theorem shift (a c b d : Nat) (x : timing «rav-ashi» a c) (y : timing «rav-ashi» b d) (h : a<b) : b=a+1 ∧ c=d+1 ∧ d=1 := by
  unfold timing at *
  grind

end Talmud.SukkahBlessingPair
