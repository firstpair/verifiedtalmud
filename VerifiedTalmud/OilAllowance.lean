import VerifiedTalmud.Catalog

namespace Talmud.OilAllowance
open Catalog
set_option autoImplicit false

def sale (p : Person) (g s n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (200*s=3*g ∧ n+s=g)

theorem net (g s n : Nat) (x : sale «rabbi-yehudah-b-ilai» g s n) : 200*n=197*g ∧ (0<g → s<n) := by
  unfold sale at *
  grind

theorem combine (g s n a b c : Nat) (x : sale «rabbi-yehudah-b-ilai» g s n) (y : sale «rabbi-yehudah-b-ilai» a b c) : sale «rabbi-yehudah-b-ilai» (g+a) (s+b) (n+c) ∧ (n<c ↔ g<a) := by
  unfold sale at *
  grind

end Talmud.OilAllowance
