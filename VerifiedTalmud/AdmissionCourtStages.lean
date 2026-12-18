import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29b:13-15. Rava and Mar son of Rav Ashi successively strengthen the conditions for recording an admission.
MODEL: Compare the objections in a deliberately convened panel. Treat explicit appointment, fixed venue and formal summons as successive hurdles, not a complete test of validity.
-/
namespace Talmud.AdmissionCourtStages
open Catalog

def test (v : Person) (j p s : Prop) := j ∧ (v=«rava» ∨ v=«mar-b-rav-ashi» ∧ p ∧ s)

def attribution13 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "הא", "אודיתא", "זימנין", "כתבינן", "וזימנין", "לא", "כתבינן", "כניפי", "ויתבי", "לא", "כתבינן", "כנפינהו", "איהו", "כתבינן"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution13.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem criterion (j p s : Prop) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (test «rava» j p s ∧ ¬test «mar-b-rav-ashi» j p s ↔ j ∧ (¬p ∨ ¬s)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«mar-b-rav-ashi»] at * <;> grind

theorem boundary (j p s : Prop) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (test «mar-b-rav-ashi» j True s ∧ ¬test «mar-b-rav-ashi» j p True ↔ j ∧ s ∧ ¬p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«mar-b-rav-ashi»] at * <;> grind

end Talmud.AdmissionCourtStages
