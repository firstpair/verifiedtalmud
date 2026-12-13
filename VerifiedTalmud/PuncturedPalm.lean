import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 1:2:6. Jonathan ben Ḥarasha asks Rabban Gamliel and the Sages about dates on a palm. Rabbi Yose stresses the case where all are punctured.
MODEL: Compare the reported whole-tree exclusion with the rejected inference that universal punctures remove the concern. Count attached fruit only.
-/
namespace Talmud.PuncturedPalm
open Catalog

def test (v : Person) (respondent : Person) (total affected : Nat) (inferBirds : Prop) := v=«jonathan-b-harasha» ∧ respondent=«rabban-gamliel» ∧ 0<affected ∧ affected≤total ∧ (inferBirds → affected<total)

theorem criterion (t a : Nat) :
    test «jonathan-b-harasha» «rabban-gamliel» t a False ∧ ¬test «jonathan-b-harasha» «rabban-gamliel» t a True ↔ 0<t ∧ a=t := by
  simp [test,«jonathan-b-harasha»,«rabban-gamliel»] at * <;> grind

theorem boundary (t a k : Nat) (h : test «jonathan-b-harasha» «rabban-gamliel» t a False) :
    test «jonathan-b-harasha» «rabban-gamliel» t (a+k) False ∧ ¬test «jonathan-b-harasha» «rabban-gamliel» t (a+k) True ↔ k=t-a := by
  simp [test,«jonathan-b-harasha»,«rabban-gamliel»] at * <;> grind

end Talmud.PuncturedPalm
