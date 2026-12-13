import VerifiedTalmud.Catalog

namespace Talmud.UshaAllowance
open Catalog
set_option autoImplicit false

def within (p : Person) (w g : Nat) := p=«rabbi-shimon-b-lakish» ∧ (5*g≤w)

theorem extra (w g k : Nat) (h : within «rabbi-shimon-b-lakish» w g) : within «rabbi-shimon-b-lakish» w (g+k) ↔ 5*k≤w-5*g := by
  unfold within at *
  grind

theorem split (w g a b : Nat) (h : within «rabbi-shimon-b-lakish» w g) (x : g=a+b) : within «rabbi-shimon-b-lakish» (w-5*a) b ∧ 4*g≤w-g := by
  unfold within at *
  grind

end Talmud.UshaAllowance
