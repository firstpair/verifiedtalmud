import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 68b:15. For favorable checks on days one and seven only, Eliezer presumes continuity, Yehoshua counts both endpoints and Akiva only the last.
MODEL: Index days one through seven and compare credited days in this exact pattern.
-/
namespace Talmud.SparseSevenDayChecks
open Catalog

def test (v : Person) (day : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ 1≤day ∧ day≤7 ∨ v=«rabbi-yehoshua-b-hananyah» ∧ (day=1 ∨ day=7) ∨ v=«rabbi-akiva» ∧ day=7

theorem criterion (d : Nat) :
    test «rabbi-eliezer-b-hyrcanus» d ∧ ¬test «rabbi-yehoshua-b-hananyah» d ∧ ¬test «rabbi-akiva» d ↔ 2≤d ∧ d≤6 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> grind

theorem boundary (d : Nat) :
    (test «rabbi-eliezer-b-hyrcanus» d ∧ test «rabbi-yehoshua-b-hananyah» d ∧ ¬test «rabbi-akiva» d ↔ d=1) ∧ (test «rabbi-eliezer-b-hyrcanus» d ∧ test «rabbi-yehoshua-b-hananyah» d ∧ test «rabbi-akiva» d ↔ d=7) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> grind

end Talmud.SparseSevenDayChecks
