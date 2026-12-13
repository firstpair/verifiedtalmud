import VerifiedTalmud.Catalog

namespace Talmud.HiddenGrowth
open Catalog
set_option autoImplicit false

def suspicion (p : Person) (l d m : Prop) := p=«rava» ∧ ((l → d ∨ m))

theorem objection (l d m : Prop) (x : suspicion «rava» l d m) (a : ¬d ∧ ¬m) : ¬l ∧ ¬suspicion «rava» True d m := by
  unfold suspicion at *
  grind

theorem limits (d m : Prop) : (suspicion «rava» True d m ∧ suspicion «rava» False d m) ↔ d ∨ m := by
  unfold suspicion at *
  grind

end Talmud.HiddenGrowth
