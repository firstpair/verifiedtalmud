import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 13b:6. Reish Lakish explains the missing ox in Ezekiel’s second list as a transformation into a cherub.
MODEL: Treat each creature’s four faces as a common remainder r, one original ox face and the replacement. Compare substitution to simply appending a new face. No identification of the unchanged faces beyond the list is needed.
-/
namespace Talmud.CherubReplacementCount
open Catalog

def test (v w : Person) (r o c : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«ezekiel» ∧ (r+o=4 ∧ o=1 ∧ r+c=4)

theorem criterion (r o c : Nat) (q : test «rabbi-shimon-b-lakish» «ezekiel» r o c) :
    r=3 ∧ c=o ∧ r+o+c=5 := by
  simp [test,«rabbi-shimon-b-lakish»,«ezekiel»] at * <;> grind

theorem boundary (r o c : Nat) (q : test «rabbi-shimon-b-lakish» «ezekiel» r o c) (n : Nat) :
    3*n+c*n=4*n ∧ o*n=c*n := by
  simp [test,«rabbi-shimon-b-lakish»,«ezekiel»] at * <;> grind

end Talmud.CherubReplacementCount
