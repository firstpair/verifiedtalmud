import VerifiedTalmud.Catalog
/-! 87a:2–4. Fix the discovery that the son died and the original belief that the father died. Vary whether the report named the father. An unspecified report leaves the personal supposition outside the content of the report. -/
namespace Talmud.TheUnspecifiedReportAndTheMistakenFather
open Catalog

def paragraph2 : List String := ["ותניא", "אמרו", "לו", "מת", "אביו", "וקרע", "ואחר", "כך", "נמצא", "בנו", "יצא", "ידי", "קריעה"]
def paragraph3 : List String := ["אמרי", "לא", "קשיא", "הא", "בסתם", "והא", "במפרש"]
def paragraph4 : List String := ["והתניא", "אמרו", "לו", "מת", "אביו", "וקרע", "ואחר", "כך", "נמצא", "בנו", "לא", "יצא", "ידי", "קריעה", "אמרו", "לו", "מת", "לו", "מת", "וכסבור", "אביו", "הוא", "וקרע", "ואחר", "כך", "נמצא", "בנו", "יצא", "ידי", "קריעה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fulfills61 (specified mistaken : Bool) := !(specified && mistaken)

theorem textualCase (s : Bool) :
    ((words.drop 16).take 4 = ["הא", "בסתם", "והא", "במפרש"] ∧
     (words.drop 21).take 13 = ["אמרו", "לו", "מת", "אביו", "וקרע", "ואחר", "כך", "נמצא", "בנו", "לא", "יצא", "ידי", "קריעה"]) ∧
    (fulfills61 s true = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    ((words.drop 34).take 16 = ["אמרו", "לו", "מת", "לו", "מת", "וכסבור", "אביו", "הוא", "וקרע", "ואחר", "כך", "נמצא", "בנו", "יצא", "ידי", "קריעה"]) ∧
    (fulfills61 false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheUnspecifiedReportAndTheMistakenFather
