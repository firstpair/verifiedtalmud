import VerifiedTalmud.Catalog
import VerifiedTalmud.ThePurchasersBetweenWritingAndLoan
/-! 13a:1–4. Import the purchaser interval from 12b. The transfer deed aligns the lien with writing, whereas an ordinary delayed loan can leave an interval. In Asi’s reply the loss undermines reliance on regular drafting practice. Only the early-date objection is considered. Leave numbered namesakes open. -/
namespace Talmud.AsisAnswerAboutTheDroppedNote
open Catalog

def paragraph1 : List String := ["בשטרי", "הקנאה", "דהא", "שעביד", "נפשיה"]
def paragraph2 : List String := ["אי", "הכי", "מתניתין", "דקתני", "אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר", "ואוקימנא", "כשחייב", "מודה", "ומשום", "שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי", "ואתי", "למטרף", "לקוחות", "שלא", "כדין", "אמאי", "לא", "יחזיר"]
def paragraph3 : List String := ["נחזי", "אי", "בשטר", "הקנאה", "הא", "שעביד", "ליה", "נפשיה", "אי", "בשטר", "דלא", "הקנאה", "ליכא", "למיחש", "דהא", "אמרת", "כי", "ליכא", "מלוה", "בהדיה", "לא", "כתבינן"]
def paragraph4 : List String := ["א\"ל", "רב", "אסי", "אע\"ג", "דשטרי", "דלאו", "הקנאה", "כי", "ליכא", "מלוה", "בהדיה", "לא", "כתבינן", "מתניתין", "כיון", "דנפל", "אתרע", "ליה", "וחיישינן", "דלמא", "אקרי", "וכתוב"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev gap := Talmud.ThePurchasersBetweenWritingAndLoan.priority
abbrev suspect (transfer lost : Bool) := !transfer && lost

theorem textualCase (w l s : Nat) :
    ((words.drop 0).take 5 = ["בשטרי", "הקנאה", "דהא", "שעביד", "נפשיה"] ∧
     (words.drop 20).take 8 = ["שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי"]) ∧
    (¬ gap w w s ∧ (gap w l s ↔ w ≤ s ∧ s < l)) := by
  refine ⟨by decide, ?_⟩
  unfold gap Talmud.ThePurchasersBetweenWritingAndLoan.priority
  omega

theorem consequence (t : Bool) :
    ((words.drop 52).take 6 = ["כי", "ליכא", "מלוה", "בהדיה", "לא", "כתבינן"] ∧
     (words.drop 58).take 3 = ["א\"ל", "רב", "אסי"] ∧
     (words.drop 72).take 8 = ["כיון", "דנפל", "אתרע", "ליה", "וחיישינן", "דלמא", "אקרי", "וכתוב"]) ∧
    (suspect t true ≠ suspect t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AsisAnswerAboutTheDroppedNote
