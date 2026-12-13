import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 67a:8-9. Rabbi Yose distinguishes what he heard about a non-priestly mother from what he did not hear about a priestly mother.
MODEL: Compare explanations of a disqualifying ground alone. Let m select maternal status instead of unborn status, p a priestly mother and d the proposed disqualification. Hold the child unborn. No positive ruling follows from silence.
-/
namespace Talmud.MaternalStatusObjection
open Catalog

def test (v : Person) (m p d : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((d ↔ (¬m ∨ ¬p)))

theorem criterion (p d : Prop) :
    test «rabbi-yose-b-chalafta» True p d ∧ ¬test «rabbi-yose-b-chalafta» False p d ↔ p ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (m x y : Prop) (q : test «rabbi-yose-b-chalafta» m False x) (k : test «rabbi-yose-b-chalafta» m True y) :
    x ∧ ((x ↔ y) ↔ ¬m) := by
  simp [test] at * <;> grind

end Talmud.MaternalStatusObjection
