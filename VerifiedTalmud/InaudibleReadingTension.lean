import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 19b:13-15. Two challenges test uniform assignments of the inaudible performances to Rabbi Yehuda or Rabbi Yose.
MODEL: Model initial permission and retrospective validity. Toggle the proposed stronger reading of Rabbi Yehuda with s, keeping Rabbi Yose’s disqualification fixed. These are hypotheses at this stage.
-/
namespace Talmud.InaudibleReadingTension
open Catalog

def test (v : Person) (s i r : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ (i ↔ s) ∧ r) ∨ (v=«rabbi-yose-b-chalafta» ∧ ¬i ∧ ¬r)

theorem criterion (s : Prop) :
    ¬((test «rabbi-yehudah-b-ilai» s True True ∨ test «rabbi-yose-b-chalafta» s True True) ∧ (test «rabbi-yehudah-b-ilai» s False True ∨ test «rabbi-yose-b-chalafta» s False True)) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (i r : Prop) :
    (test «rabbi-yehudah-b-ilai» True i r ∨ test «rabbi-yose-b-chalafta» True i r) ∧ (test «rabbi-yehudah-b-ilai» False i r ∨ test «rabbi-yose-b-chalafta» False i r) ↔ ¬i ∧ ¬r := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.InaudibleReadingTension
