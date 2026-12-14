import VerifiedTalmud.Catalog

namespace Talmud.SharedWarningCount
open Catalog
set_option autoImplicit false

def count (p : Person) (a b n : Nat) := p=«rabbi-yishmael-b-elisha» ∧ n=a+2*b ∨ p=«rabbi-akiva» ∧ n=a+b

theorem excess (a b n m : Nat) (x : count «rabbi-yishmael-b-elisha» a b n) (y : count «rabbi-akiva» a b m) : n-m=b ∧ m≤n ∧ n≤2*m := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold count at *
  grind

theorem recover (a b n m : Nat) (x : count «rabbi-yishmael-b-elisha» a b n) (y : count «rabbi-akiva» a b m) : a=2*m-n ∧ (n=m ↔ b=0) := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold count at *
  grind

end Talmud.SharedWarningCount
