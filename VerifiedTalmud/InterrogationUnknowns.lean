import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 40a:1-4. Rabbi Yose requires the three interrogations of day, hour and place rather than seven.
MODEL: Compare his test to restoring all four other questions as essential. Treat them as supplementary if asked on the shorter reading. Contradictions in either category always invalidate.
-/
namespace Talmud.InterrogationUnknowns
open Catalog

def test (v : Person) (u c d x s : Prop) := v=«rabbi-yose-b-chalafta» ∧ (¬u ∧ ¬c ∧ ¬d ∧ (s → ¬x))

theorem criterion (u c d x : Prop) :
    test «rabbi-yose-b-chalafta» u c d x False ∧ ¬test «rabbi-yose-b-chalafta» u c d x True ↔ ¬u ∧ x ∧ ¬c ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (u c d x : Prop) (h : test «rabbi-yose-b-chalafta» u c d x False) :
    (test «rabbi-yose-b-chalafta» x c d u False ↔ ¬x) ∧ ¬test «rabbi-yose-b-chalafta» u c True False False := by
  simp [test] at * <;> grind

end Talmud.InterrogationUnknowns
