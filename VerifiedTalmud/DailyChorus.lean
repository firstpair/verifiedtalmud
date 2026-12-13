import VerifiedTalmud.Catalog

namespace Talmud.DailyChorus
open Catalog
set_option autoImplicit false

def chorus (p : Person) (a b c : Nat) := p=«rav» ∧ a=1 ∧ b=2 ∧ c=3

theorem total (a b c : Nat) (h : chorus «rav» a b c) : a+b+c=6 ∧ c=a+b := by
  unfold chorus at *
  grind

theorem contrast (a b c : Nat) (h : chorus «rav» a b c) : a+b+c=2*(1+1+1) ∧ a+b+c=3+c := by
  unfold chorus at *
  grind

end Talmud.DailyChorus
