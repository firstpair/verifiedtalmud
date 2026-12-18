import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 38b:14-16. Rava reads the exclusion as directed at taking possession to sell while Rav Sheshet argues for complete exclusion.
MODEL: Test compatibility with the two prohibitions, assuming that selling requires taking control. Passing the narrower test does not imply positive authorization.
-/
namespace Talmud.AbsentOwnersSaleScope
open Catalog

def test (v : Person) (d s : Prop) := (s → d) ∧ (v=«rava» ∧ ¬s ∨ v=«rav-sheshet» ∧ ¬d)

def attribution14 : List String := ["מיתיבי", "ר\"א", "אומר", "ממשמע", "שנאמר", "(שמות", "כב,", "כג)", "וחרה", "אפי", "והרגתי", "אתכם", "יודע", "אני", "שנשותיהם", "אלמנות", "ובניהם", "יתומים", "אלא", "מה", "ת\"ל", "והיו", "נשיכם", "וגו'"]
def attribution16 : List String := ["הוה", "עובדא", "בנהרדעא", "ופשטה", "רב", "ששת", "מהא", "מתני'", "א\"ל", "רב", "עמרם", "דלמא", "לירד", "ולמכור", "תנן", "א\"ל", "דלמא", "מפומבדיתא", "את", "דמעיילין", "פילא", "בקופא", "דמחטא", "והא", "דומיא", "דנשותיהם", "[ובניהם]", "קתני", "מה", "התם", "כלל", "לא", "אף", "הכא", "נמי", "כלל", "לא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution14.drop 1).take 2 = ["ר\"א", "אומר"]) else
  if p = «rav-amram» then decide ((attribution16.drop 9).take 2 = ["רב", "עמרם"]) else
  false

theorem criterion (d s : Prop) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rav-amram» = true) ∧
    (test «rava» d s ∧ ¬test «rav-sheshet» d s ↔ d ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«rav-sheshet»] at * <;> grind

theorem boundary (d s : Prop) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rav-amram» = true) ∧
    ((test «rava» d s ∨ test «rava» d (¬s)) ∧ ¬(test «rav-sheshet» d s ∨ test «rav-sheshet» d (¬s)) ↔ d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«rav-sheshet»] at * <;> grind

end Talmud.AbsentOwnersSaleScope
