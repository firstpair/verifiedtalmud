import VerifiedTalmud.Catalog

namespace Talmud.OppositeFood
open Catalog
set_option autoImplicit false

def reachable (p : Person) (a b : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (a+b≤2000)

theorem equal (a : Nat) : (reachable «rabbi-eliezer-b-hyrcanus» a a ↔ a≤1000) := by
  unfold reachable at *
  grind

theorem shift (a b k : Nat) (x : reachable «rabbi-eliezer-b-hyrcanus» a b) : (reachable «rabbi-eliezer-b-hyrcanus» (a+k) b ↔ k≤2000-(a+b)) := by
  unfold reachable at *
  grind

end Talmud.OppositeFood
