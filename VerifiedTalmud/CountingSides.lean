import VerifiedTalmud.Catalog

namespace Talmud.CountingSides
open Catalog
set_option autoImplicit false

def votes (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-pazi» ∧ (a=2 ∧ b=2)

theorem tie (a b m n : Nat) (x : votes «rabbi-yehudah-b-pazi» a b) : (a+m>b+n ↔ m>n) ∧ a+b=4 := by
  unfold votes at *
  grind

theorem doubleCount (a b : Nat) (x : votes «rabbi-yehudah-b-pazi» a b) : a+1>b ∧ a+1≤b+1 ∧ ¬(a>b) := by
  unfold votes at *
  grind

end Talmud.CountingSides
