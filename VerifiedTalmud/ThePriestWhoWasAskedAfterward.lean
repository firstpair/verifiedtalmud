import VerifiedTalmud.Catalog
/-! 72a:11. The husband would abstain if already aware. The proposed case separates knowledge before eating from later discovery. Assume the named priest answers definitively about the claimed tithing. His denial supplies the later discovery. -/
namespace Talmud.ThePriestWhoWasAskedAfterward
open Catalog

def words : List String := ["גמ׳", "מאכילתו", "שאינו", "מעושר:", "היכי", "דמי", "אי", "דידע", "נפרוש", "אי", "דלא", "ידע", "מנא", "ידע", "לא", "צריכא", "דאמרה", "ליה", "פלוני", "כהן", "תיקן", "לי", "את", "הכרי", "ואזיל", "שייליה", "ואשתכח", "שיקרא:"]

abbrev discovery660 (knew asked confirmed : Bool) := !knew && asked && !confirmed

theorem textualCase (a c : Bool) :
    ((words.drop 6).take 8 = ["אי", "דידע", "נפרוש", "אי", "דלא", "ידע", "מנא", "ידע"]) ∧
    (discovery660 true a c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (a c : Bool) :
    ((words.drop 16).take 12 = ["דאמרה", "ליה", "פלוני", "כהן", "תיקן", "לי", "את", "הכרי", "ואזיל", "שייליה", "ואשתכח", "שיקרא:"]) ∧
    (discovery660 false a c = true ↔ a = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.ThePriestWhoWasAskedAfterward
