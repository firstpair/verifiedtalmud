import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:9:9. The report in Rav Yehuda’s name sets a three-word upper and two-word middle minimum. Rav Ḥisda’s reported layout has two on the bottom.
MODEL: Only the stated numerical lower bounds are compared across the different shapes. Leave the uncertain middle constraint open in the second layout.
-/
namespace Talmud.ManuscriptLineMinimum
open Catalog

def test (v : Person) (top middle bottom : Nat) := 3≤top ∧ (v=«rav-yehudah-b-yechezkel» ∧ 2≤middle ∨ v=«rav-chisda» ∧ 2≤bottom)

theorem criterion (t m b : Nat) (_h : test «rav-yehudah-b-yechezkel» t m b) (_k : test «rav-chisda» t m b) :
    t+m+b≤7 ↔ t=3 ∧ m=2 ∧ b=2 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-chisda»] at * <;> grind

theorem boundary (t m b : Nat) (_h : test «rav-yehudah-b-yechezkel» t m b) (_k : t+m+b<7) :
    ¬test «rav-chisda» t m b ∧ b≤1 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-chisda»] at * <;> grind

end Talmud.ManuscriptLineMinimum
