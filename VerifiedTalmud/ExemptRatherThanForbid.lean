import VerifiedTalmud.Catalog
/-! 3a:8–10. The first flag says the Mishnah used forbid; the second that one would infer ḥalitza is still required. She is forbidden only where the mitzva of levirate marriage would apply, that is, when the deceased brother had the forbidden relative as a wife. Elsewhere she is permitted, so the Mishnah says exempt. -/
namespace Talmud.ExemptRatherThanForbid
open Catalog

def paragraph8 : List String := ["ומאי", "איריא", "דתנא", "פוטרות", "ליתני", "אוסרות", "אי", "תנא", "אוסרות", "הוה", "אמינא", "אסור", "לייבם", "אבל", "מיחלץ", "חלצה", "קמ\"ל"]
def paragraph9 : List String := ["וליתני", "אסורה", "לחלוץ", "מאי", "קעביד", "אלמה", "לא", "אם", "אתה", "אומר", "חולצת", "מתייבמת"]
def paragraph10 : List String := ["כיון", "דבמקום", "מצוה", "הוא", "דאסירה", "צרה", "ושלא", "במקום", "מצוה", "שריא", "משום", "הכי", "תני", "פוטרות"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev rivalForbidden (mitzvaApplies relativeWasWife : Bool) := mitzvaApplies && relativeWasWife
abbrev wordForbidMisleads (saysForbid halitzaStillDue : Bool) := saysForbid && halitzaStillDue

theorem textualCase (h : Bool) :
    ((words.drop 6).take 10 = ["אי", "תנא", "אוסרות", "הוה", "אמינא", "אסור", "לייבם", "אבל", "מיחלץ", "חלצה"]) ∧
    (wordForbidMisleads true h = h ∧ wordForbidMisleads false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m w : Bool) :
    ((words.drop 29).take 10 = ["כיון", "דבמקום", "מצוה", "הוא", "דאסירה", "צרה", "ושלא", "במקום", "מצוה", "שריא"]) ∧
    (rivalForbidden m w = true ↔ m = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

end Talmud.ExemptRatherThanForbid
