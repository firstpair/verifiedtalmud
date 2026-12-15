import VerifiedTalmud.Catalog
/-! 85b:9–10. The distinction concerns completeness. The acknowledged atonement language is consistent with denying complete atonement. The alternative asks whether the obligation survives Yom Kippur. Compare the resulting classes without identifying the explanations. -/
namespace Talmud.AtonementAndTheRemainingObligation
open Catalog

def paragraph9 : List String := ["גמ׳", "אשם", "ודאי", "אין", "אשם", "תלוי", "לא", "והא", "כפרה", "כתיבא", "ביה", "הנך", "מכפרי", "כפרה", "גמורה", "אשם", "תלוי", "אינו", "מכפר", "כפרה", "גמורה"]
def paragraph10 : List String := ["אי", "נמי", "הנך", "אין", "אחר", "מכפר", "כפרתן", "אשם", "תלוי", "אחר", "מכפר", "כפרתן", "דתנן", "חייבי", "חטאות", "ואשמות", "ודאין", "שעבר", "עליהן", "יוה\"כ", "חייבין", "אשמות", "תלוין", "פטורין"]

def words : List String := paragraph9 ++ paragraph10
inductive Offering where | sin | definite | provisional deriving DecidableEq
open Offering
abbrev completeAtonement (o : Offering) := o ≠ provisional
abbrev remainsDue (o : Offering) (dayPassed : Bool) := dayPassed = false ∨ o = sin ∨ o = definite

theorem textualCase  :
    ((words.drop 7).take 4 = ["והא", "כפרה", "כתיבא", "ביה"] ∧
     (words.drop 15).take 6 = ["אשם", "תלוי", "אינו", "מכפר", "כפרה", "גמורה"]) ∧
    (completeAtonement definite ∧ ¬ completeAtonement provisional) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Offering) :
    ((words.drop 21).take 7 = ["אי", "נמי", "הנך", "אין", "אחר", "מכפר", "כפרתן"] ∧
     (words.drop 38).take 7 = ["שעבר", "עליהן", "יוה\"כ", "חייבין", "אשמות", "תלוין", "פטורין"]) ∧
    (remainsDue o true ↔ completeAtonement o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AtonementAndTheRemainingObligation
