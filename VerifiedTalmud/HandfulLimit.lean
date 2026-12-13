import VerifiedTalmud.Catalog

namespace Talmud.HandfulLimit
open Catalog
set_option autoImplicit false

def hand (p : Person) (n h : Nat) := p=«rabbi-yishmael-b-yose» ∧ (0<n ∧ n≤h)

theorem split (a b h : Nat) (x : hand «rabbi-yishmael-b-yose» (a+b) h) (y : 0<a) (z : 0<b) : hand «rabbi-yishmael-b-yose» a h ∧ hand «rabbi-yishmael-b-yose» b h ∧ a<h ∧ b<h := by
  unfold hand at *
  grind

theorem combine (a b h : Nat) (x : hand «rabbi-yishmael-b-yose» a h) (y : hand «rabbi-yishmael-b-yose» b h) : (¬hand «rabbi-yishmael-b-yose» (a+b) h ↔ h-a<b) ∧ a+b≤2*h := by
  unfold hand at *
  grind

end Talmud.HandfulLimit
