import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 26b:10-11. Rav Yehuda explains Rabbi Yohanan’s majority ignition requirement against the first-ignition view.
MODEL: Measure equal parts touched by fire, following the Hebrew ignition language. Let j select majority and x out of n be ignited.
-/
namespace Talmud.HandfulMajorityTiming
open Catalog

def test (v w : Person) (j : Prop) (x n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rabbi-yochanan-b-napacha» ∧ (x≤n ∧ 0<x ∧ (j → n<2*x))

theorem criterion (x n : Nat) :
    test «rav-yehudah-b-yechezkel» «rabbi-yochanan-b-napacha» False x n ∧ ¬test «rav-yehudah-b-yechezkel» «rabbi-yochanan-b-napacha» True x n ↔ 0<x ∧ 2*x≤n := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (x n : Nat) (q : 0<n) (h : x≤n) (k : ¬test «rav-yehudah-b-yechezkel» «rabbi-yochanan-b-napacha» True x n) (l : ¬test «rav-yehudah-b-yechezkel» «rabbi-yochanan-b-napacha» True (n-x) n) :
    2*x=n ∧ test «rav-yehudah-b-yechezkel» «rabbi-yochanan-b-napacha» False x n := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.HandfulMajorityTiming
