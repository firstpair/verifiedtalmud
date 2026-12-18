import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 60a:5-6. The version transmitted by Rav Huna faces an objection from Rav Amram’s contrary report about the underlying rule.
MODEL: Test the additional assumption that the accepted ruling requires acceptance of its proposed reason. Keep that dependency defeasible since the difficulty remains open.
-/
namespace Talmud.CompetingTransmissionPressure
open Catalog

def test (v w : Person) (a r e : Prop) := v=«rav-huna» ∧ w=«rav-amram» ∧ ((a ∧ r → e) ∧ ¬e)

def attribution5 : List String := ["איכא", "דאמרי", "אמר", "רב", "הונא", "אמר", "רב", "מאי", "טעמא", "דרבי", "אליעזר", "בן", "יעקב", "סבר", "לה", "כרבי", "אלעזר"]
def attribution6 : List String := ["ומי", "סבר", "לה", "כותיה", "והא", "קיימא", "לן", "משנת", "ר'", "אליעזר", "בן", "יעקב", "קב", "ונקי", "ואילו", "בהא", "אמר", "רב", "עמרם", "אמר", "רב", "אין", "הלכה", "כרבי", "אלעזר", "קשיא"]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-yevamot-60a» then decide ((attribution5.drop 9).take 4 = ["דרבי", "אליעזר", "בן", "יעקב"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution5.drop 15).take 2 = ["כרבי", "אלעזר"]) else
  if p = «rav» then decide ((attribution6.drop 19).take 4 = ["אמר", "רב", "אין", "הלכה"]) else
  false

theorem criterion (a r e : Prop) (h : test «rav-huna» «rav-amram» a r e) (q : a) :
    (participant «eliezer-ben-yaakov-yevamot-60a» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «rav» = true) ∧
    (¬r ∧ ¬test «rav-huna» «rav-amram» a True e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-amram»] at * <;> grind

theorem boundary (a r : Prop) :
    (participant «eliezer-ben-yaakov-yevamot-60a» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «rav» = true) ∧
    (¬test «rav-huna» «rav-amram» a r False ∧ ¬test «rav-huna» «rav-amram» a r True ↔ a ∧ r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-amram»] at * <;> grind

end Talmud.CompetingTransmissionPressure
