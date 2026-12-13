import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29b:13-15. Rava and Mar son of Rav Ashi successively strengthen the conditions for recording an admission.
MODEL: Compare the objections in a deliberately convened panel. Treat explicit appointment, fixed venue and formal summons as successive hurdles, not a complete test of validity.
-/
namespace Talmud.AdmissionCourtStages
open Catalog

def test (v : Person) (j p s : Prop) := j ∧ (v=«rava» ∨ v=«mar-b-rav-ashi» ∧ p ∧ s)

theorem criterion (j p s : Prop) :
    test «rava» j p s ∧ ¬test «mar-b-rav-ashi» j p s ↔ j ∧ (¬p ∨ ¬s) := by
  simp [test,«rava»,«mar-b-rav-ashi»] at * <;> grind

theorem boundary (j p s : Prop) :
    test «mar-b-rav-ashi» j True s ∧ ¬test «mar-b-rav-ashi» j p True ↔ j ∧ s ∧ ¬p := by
  simp [test,«rava»,«mar-b-rav-ashi»] at * <;> grind

end Talmud.AdmissionCourtStages
