import VerifiedTalmud.Catalog

namespace Talmud.FortyWorks
open Catalog
set_option autoImplicit false

def count (p : Person) (a b c : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a+b=40 ∧ b=1 ∧ c≤a)

theorem listed (a b c : Nat) (x : count «rabbi-yehudah-b-ilai» a b c) : a=39 ∧ c<40 ∧ (c=39 ↔ c=a) := by
  unfold count at *
  grind

theorem shortfall (a b c : Nat) (x : count «rabbi-yehudah-b-ilai» a b c) : 40-c=1+(a-c) ∧ (40-c>1 ↔ c<a) := by
  unfold count at *
  grind

end Talmud.FortyWorks
