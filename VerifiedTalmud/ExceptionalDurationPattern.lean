import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 70a:8. Abaye reports an exception to a list of three standard durations.
MODEL: Compare the narrative’s fixed endpoints with a variable endpoint r. Analyze the text only without treating it as medical advice.
-/
namespace Talmud.ExceptionalDurationPattern
open Catalog

def test (v : Person) (d : Prop) (r t : Nat) := v=«abaye» ∧ ((d ∧ t=r ∨ ¬d ∧ (t=3 ∨ t=7 ∨ t=12)))

theorem criterion (r t : Nat) (h : test «abaye» True r t) :
    ¬test «abaye» False r t ↔ r<3 ∨ (3<r ∧ r<7) ∨ (7<r ∧ r<12) ∨ 12<r := by
  simp [test] at * <;> grind

theorem boundary (r x y : Nat) (h : test «abaye» False r x) (q : test «abaye» False r y) (k : x<y) :
    x+4≤y ∧ (¬test «abaye» True r x ∨ ¬test «abaye» True r y) := by
  simp [test] at * <;> grind

end Talmud.ExceptionalDurationPattern
