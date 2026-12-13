import VerifiedTalmud.Catalog

namespace Talmud.PsalmExclusion
open Catalog
set_option autoImplicit false

def count (p : Person) (e n : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (e≤19 ∧ n+e=19)

theorem one (e n : Nat) (x : count «rabbi-yehoshua-b-levi» e n) : n=18 ↔ e=1 := by
  unfold count at *
  grind

theorem doubleExclusion (e n : Nat) (x : count «rabbi-yehoshua-b-levi» e n) (y : 1<e) : n≤17 ∧ ¬count «rabbi-yehoshua-b-levi» e 18 := by
  unfold count at *
  grind

end Talmud.PsalmExclusion
