import VerifiedTalmud.Catalog

namespace Talmud.RecoveredFirstChoice
open Catalog
set_option autoImplicit false

def preferFirst (p : Person) (a b : Nat) := p=«rabbi-yose-b-chalafta» ∧ (b≤a)

theorem order (a b : Nat) : (preferFirst «rabbi-yose-b-chalafta» a b ∧ preferFirst «rabbi-yose-b-chalafta» b a) ↔ a=b := by
  unfold preferFirst at *
  grind

theorem improvement (a b d : Nat) (x : preferFirst «rabbi-yose-b-chalafta» a b) : ¬preferFirst «rabbi-yose-b-chalafta» a (b+d) ↔ a-b<d := by
  unfold preferFirst at *
  grind

end Talmud.RecoveredFirstChoice
