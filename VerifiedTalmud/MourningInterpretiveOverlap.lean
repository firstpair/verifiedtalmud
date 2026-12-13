import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 27b:16-17. Rav Yehuda identifies a childless death and Rav Huna a repeated transgression as the object of lament.
MODEL: Treat these as predicates, not rival decisions on mourning obligations. Count occurrences of one offense. Apparent license is distinguished from actual permission.
-/
namespace Talmud.MourningInterpretiveOverlap
open Catalog

def test (v : Person) (c n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ c=0 ∨ v=«rav-huna» ∧ n≥2

theorem criterion (c n : Nat) :
    (test «rav-yehudah-b-yechezkel» c n ↔ test «rav-huna» c n) ↔ (c=0 ∧ n≥2 ∨ c>0 ∧ n<2) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-huna»] at * <;> grind

theorem boundary (c n : Nat) :
    test «rav-yehudah-b-yechezkel» c n ∧ ¬test «rav-huna» c n ∧ test «rav-huna» c (n+1) ↔ c=0 ∧ n=1 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-huna»] at * <;> grind

end Talmud.MourningInterpretiveOverlap
