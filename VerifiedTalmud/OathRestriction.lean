import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 106a:16-18. Rava limits Rav’s exemption to an alleged loss with witnesses but no admission. Rav Ashi challenges this reconstruction.
MODEL: Hold the oath fixed. Treat theft and loss as exhaustive alternatives and test only Rava’s suggested scope.
-/
namespace Talmud.OathRestriction
open Catalog

def test (v : Person) (theft admitted witnessed : Prop) := v=«rava» ∧ ¬theft ∧ ¬admitted ∧ witnessed

def attribution16 : List String := ["אלא", "אמר", "רבא", "כל", "הודה", "לא", "שנא", "טוען", "טענת", "אבד", "ולא", "שנא", "טוען", "טענת", "גנב", "(נמי)", "לא", "אמר", "רב", "דהא", "כתיב", "והתודה", "דבעי", "שלומי", "קרן", "וחומש"]
def attribution18 : List String := ["אזל", "רב", "גמדא", "ואמרה", "לשמעתא", "קמיה", "דרב", "אשי", "אמר", "ליה", "השתא", "ומה", "רב", "המנונא", "תלמידיה", "דרב", "וידע", "דאמר", "רב", "הודה", "וקמותיב", "הודה", "ואת", "אמרת", "הודה", "לא", "אמר", "רב"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution16.drop 17).take 3 = ["אמר", "רב", "דהא"]) else
  if p = «rav-gamda» then decide ((attribution18.drop 1).take 2 = ["רב", "גמדא"]) else
  if p = «rav-ashi» then decide ((attribution18.drop 6).take 2 = ["דרב", "אשי"]) else
  if p = «rav-hamnuna-(i)» then decide ((attribution18.drop 12).take 2 = ["רב", "המנונא"]) else
  false

theorem distinguish (a w : Prop) :
    (participant «rav» = true ∧
     participant «rav-gamda» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-hamnuna-(i)» = true) ∧
    (¬(test «rava» False a w ↔ test «rava» True a w) ↔ w ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem evidence (t w : Prop) :
    (participant «rav» = true ∧
     participant «rav-gamda» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-hamnuna-(i)» = true) ∧
    ((test «rava» t False w ∧ ¬test «rava» t True w) ↔ ¬t ∧ w) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.OathRestriction
