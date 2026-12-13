import VerifiedTalmud.Catalog

namespace Talmud.WinnowingExpense
open Catalog
set_option autoImplicit false

def adequate (p : Person) (y e : Nat) := p=«rabbi-shimon-b-lakish» ∧ e+2≤y

theorem cost (y e : Nat) : (3≤y ∧ ¬adequate «rabbi-shimon-b-lakish» y e) ↔ 3≤y ∧ y<e+2 := by
  unfold adequate at *
  grind

theorem cross (y e : Nat) (x : adequate «rabbi-shimon-b-lakish» y e) (n : Nat) : ¬adequate «rabbi-shimon-b-lakish» y (e+n) ↔ y-e-2<n := by
  unfold adequate at *
  grind

end Talmud.WinnowingExpense
