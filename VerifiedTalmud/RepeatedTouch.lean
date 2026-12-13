import VerifiedTalmud.Catalog

namespace Talmud.RepeatedTouch
open Catalog
set_option autoImplicit false

def pieces (p : Person) (a b t : Nat) := p=«rabbi-dosa-b-harkinas» ∧ (a<t ∧ b<t ∧ t≤a+b)

theorem both (a b t : Nat) (x : pieces «rabbi-dosa-b-harkinas» a b t) : 0<a ∧ 0<b ∧ t-a≤b ∧ t-b≤a := by
  unfold pieces at *
  grind

theorem boundary (a b t : Nat) (x : pieces «rabbi-dosa-b-harkinas» a b t) : (pieces «rabbi-dosa-b-harkinas» a (t-a) t) ∧ (a+b=t ↔ b=t-a) := by
  unfold pieces at *
  grind

end Talmud.RepeatedTouch
