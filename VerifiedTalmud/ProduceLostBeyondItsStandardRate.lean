import VerifiedTalmud.Catalog
/-! 38a:9–10. The first flag says the produce lost more than its standard rate, the second that this is common. It is uncommon, so the owner may separate teruma on it elsewhere without concern. The first flag says the loss exceeded the standard rate, the second that the sale is to priests. Since the owner may have declared it teruma, it is sold to priests at the price of teruma. -/
namespace Talmud.ProduceLostBeyondItsStandardRate
open Catalog

def paragraph9 : List String := ["מיתיבי", "לפיכך", "בעה\"ב", "עושה", "אותן", "תרומה", "ומעשר", "על", "מקום", "אחר", "וליחוש", "דלמא", "הוו", "להו", "יותר", "מכדי", "חסרונן", "וזבנינהו", "וקא", "אכיל", "טבלים", "יותר", "מכדי", "חסרונן", "לא", "שכיח"]
def paragraph10 : List String := ["ואי", "משתכחי", "מאי", "מזבנינן", "להו", "וליחוש", "שמא", "עשאן", "בעל", "הבית", "תרומה", "ומעשר", "על", "מקום", "אחר", "כי", "מזבנינן", "נמי", "לכהנים", "בדמי", "תרומה", "מזבנינן", "להו"]

def words : List String := paragraph9 ++ paragraph10
abbrev concern (exceedsStandard common : Bool) : Bool := exceedsStandard && common
abbrev saleAllowed (excess toPriests : Bool) : Bool := !excess || toPriests

theorem textualCase (e : Bool) :
    ((words.drop 21).take 5 = ["יותר", "מכדי", "חסרונן", "לא", "שכיח"]) ∧
    (concern e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    ((words.drop 41).take 8 = ["כי", "מזבנינן", "נמי", "לכהנים", "בדמי", "תרומה", "מזבנינן", "להו"]) ∧
    (saleAllowed true p = p ∧ saleAllowed false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProduceLostBeyondItsStandardRate
