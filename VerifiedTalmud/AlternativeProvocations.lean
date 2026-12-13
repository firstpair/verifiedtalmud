import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 142a:9. Two accounts of what Aher saw accompany Yosef’s counterfactual about interpretation.
MODEL: Treat each story as sufficient to explain the observation in its report. Do not infer the other event did not occur.
-/
namespace Talmud.AlternativeProvocations
open Catalog

def witness (observer subject : Person) (ladder translator : Prop) :=
  observer = «elisha-ben-abuya» ∧
  (ladder ∨ (subject = «chutspit-the-translator» ∧ translator))

def consistent (v : Person) (future sinned : Prop) :=
  v = «rav-yosef-b-chiyya» ∧ (future → ¬sinned)

theorem sharedInference (a b f : Prop) :
    (witness «elisha-ben-abuya» «chutspit-the-translator» a b ∧
      consistent «rav-yosef-b-chiyya» f True) ↔ (a ∨ b) ∧ ¬ f := by
  simp [consistent, witness]

theorem cannotIdentify (f : Prop)
    (h : consistent «rav-yosef-b-chiyya» f True) :
    ¬ (∀ a b, witness «elisha-ben-abuya» «chutspit-the-translator» a b →
      consistent «rav-yosef-b-chiyya» f True → b) := by
  intro allCases
  exact allCases True False (by simp [witness]) h

end Talmud.AlternativeProvocations
