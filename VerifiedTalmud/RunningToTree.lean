import VerifiedTalmud.Catalog

namespace Talmud.RunningToTree
open Catalog
set_option autoImplicit false

def reachable (p : Person) (t n w : Nat) := p=«rava» ∧ (t≤n ∧ n<w)

theorem margin (t n w : Nat) (x : reachable «rava» t n w) : t<w ∧ n-t<w-t := by
  unfold reachable at *
  grind

theorem delay (t n w d : Nat) (x : reachable «rava» t n w) (h : d≤n) : (reachable «rava» t (n-d) w ↔ d≤n-t) := by
  unfold reachable at *
  grind

end Talmud.RunningToTree
