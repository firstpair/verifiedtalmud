import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 5b:7-8. Rav Huna and Rav Huna son of Rav Yehoshua use different breach standards.
MODEL: Compare cited benchmark sizes only, with a parameter for handbreadths per cubit. No decision about equality at the cutoff.
-/
namespace Talmud.AlleyBreachReference
open Catalog

def test (v : Person) (c x : Nat) := v=«rav-huna» ∧ x=4 ∨ v=«rav-huna-b-r-yehoshua» ∧ x=10*c

theorem criterion (c x y : Nat) (q : test «rav-huna» c x) (r : test «rav-huna-b-r-yehoshua» c y) (k : 0<c) :
    x+6≤y ∧ (x+6=y ↔ c=1) := by
  simp [test,«rav-huna»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (c x y : Nat) (q : test «rav-huna» c x) (r : test «rav-huna-b-r-yehoshua» c y) (k : 0<c) :
    x<x+1 ∧ x+1<y ∧ ¬test «rav-huna-b-r-yehoshua» c (x+1) := by
  simp [test,«rav-huna»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.AlleyBreachReference
