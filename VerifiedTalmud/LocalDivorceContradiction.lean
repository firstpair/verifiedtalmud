import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:5:3. Rabbi Yudan asks whether witnesses denying any divorce in the named place contradict a personal claim.
MODEL: Track consistency of the claim and the denial about the very same place. A personal event implies some local event, without assuming the converse or ruling on witness credibility.
-/
namespace Talmud.LocalDivorceContradiction
open Catalog

def test (v : Person) (p s d : Prop) := v=«rabbi-yudan» ∧ ((p → s) ∧ (d → ¬s))

theorem criterion (p s d : Prop) (q : test «rabbi-yudan» p s d) (h : d) :
    ¬p ∧ ¬test «rabbi-yudan» True s d := by
  simp [test] at * <;> grind

theorem boundary (p s d : Prop) (q : test «rabbi-yudan» p s d) (h : s) :
    ¬d ∧ test «rabbi-yudan» False s d ∧ test «rabbi-yudan» True s d := by
  simp [test] at * <;> grind

end Talmud.LocalDivorceContradiction
