import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 3b:3. Three document defects are distinguished from their consequence for children after remarriage.
MODEL: Represent the listed forms separately using witness count, date and autograph status. Treat the plural witness case as at least two and draw no conclusions for unlisted defects.
-/
namespace Talmud.DateWitnessPatterns
open Catalog

def test (a d : Prop) (n : Nat) := (a ∧ n=0) ∨ (¬d ∧ 2≤n) ∨ (d ∧ n=1)

theorem criterion (a : Prop) (n : Nat) :
    test a False n ∧ ¬test a True n ↔ 2≤n := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) (n : Nat) :
    test a False n ∧ test a True n ↔ a ∧ n=0 := by
  simp [test] at * <;> grind

end Talmud.DateWitnessPatterns
