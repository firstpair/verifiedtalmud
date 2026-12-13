import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 63b:5-6. Rabbi Yehuda and Rabbi Shimon give the two oil expressions different force for oven offerings.
MODEL: Restrict to the alternatives discussed, all loaves, all wafers or equal halves. Quantities are positive in total. Make no claim about other ratios or after-the-fact validity.
-/
namespace Talmud.OvenVowAlternatives
open Catalog

def test (v : Person) (x y : Nat) := 0<x+y ∧ (v=«rabbi-yehudah-b-ilai» ∧ (x=0 ∨ y=0) ∨ v=«shimon-bar-yochai» ∧ (x=0 ∨ y=0 ∨ x=y))

theorem criterion (x y : Nat) :
    test «shimon-bar-yochai» x y ∧ ¬test «rabbi-yehudah-b-ilai» x y ↔ 0<x ∧ x=y := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (x y : Nat) (h : test «shimon-bar-yochai» x y) (r : x+y=2*5) (q : ¬test «rabbi-yehudah-b-ilai» x y) :
    x=5 ∧ y=5 := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.OvenVowAlternatives
