import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:2:4. One account has Menahem leave with eighty pairs of students.
MODEL: Count distinct students, with Menahem additional. Partition the departing group between two destinations as a test of the reported count, without claiming a historical division.
-/
namespace Talmud.MenahemStudentPairs
open Catalog

def test (v : Person) (a b : Nat) := v=«menahem-colleague-of-hillel» ∧ (a+b=1+2*80)

theorem criterion (a b : Nat) (h : test «menahem-colleague-of-hillel» a b) :
    81≤a ∨ 81≤b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (h : test «menahem-colleague-of-hillel» a b) :
    a%2=1 ↔ b%2=0 := by
  simp [test] at * <;> grind

end Talmud.MenahemStudentPairs
