import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 41a:27-28. The explicit identification of the questioner as Rabban Yohanan ben Zakkai is reconciled through his student role.
MODEL: Distinguish proposing the fig question as a student with accepted reasoning from acting as a presiding judge. Model how attribution is possible, not the historical date of appointment.
-/
namespace Talmud.StudentAndDecision
open Catalog

def test (v : Person) (s j a : Prop) := v=«rabban-yochanan-b-zakkai» ∧ (j ∨ s ∧ a)

theorem criterion (s a : Prop) :
    test «rabban-yochanan-b-zakkai» s False a ∧ ¬test «rabban-yochanan-b-zakkai» s False False ↔ s ∧ a := by
  simp [test] at * <;> grind

theorem boundary (s j a : Prop) (h : test «rabban-yochanan-b-zakkai» s j a) (q : ¬(s ∧ j)) :
    (¬j ↔ s) ∧ (¬a → j) := by
  simp [test] at * <;> grind

end Talmud.StudentAndDecision
