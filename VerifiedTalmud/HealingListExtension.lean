import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 29a:7. The anonymous baraita counts six items and an alternative adds small fish.
MODEL: Formalize only the size and overlap of reported lists, without endorsing their efficacy. Let x count shared entries and a and b entries unique to the first and second lists. Inclusion forces a to vanish.
-/
namespace Talmud.HealingListExtension
open Catalog

def test (x a b : Nat) := x+a=6 ∧ x+b=7 ∧ a=0

theorem criterion (x a b : Nat) (h : test x a b) :
    x=6 ∧ b=1 ∧ x+a+b=7 := by
  simp [test] at * <;> omega

theorem boundary (x a b : Nat) (h : x+a=6) (k : x+b=7) :
    (test x a b ↔ b=1) ∧ (¬test x a b → 2≤b) := by
  simp [test] at * <;> omega

end Talmud.HealingListExtension
