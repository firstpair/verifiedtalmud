import VerifiedTalmud.Catalog
/-! 15a:15–16. He was sold for six years; when the Jubilee comes after two or three, it releases him early. One might penalize a thief sold by the court; the second flag marks the verse that releases him anyway. -/
namespace Talmud.SoldByTheCourtNotPenalized
open Catalog

def paragraph15 : List String := ["אי", "בנרצע", "הרי", "כבר", "אמור", "הא", "אין", "הכתוב", "מדבר", "אלא", "במכרוהו", "ב\"ד", "שתים", "ושלש", "שנים", "לפני", "היובל", "שהיובל", "מוציאו", "ואי", "ס\"ד", "יליף", "שכיר", "שכיר", "למה", "לי", "נילף", "שכיר", "שכיר"]
def paragraph16 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "לעולם", "יליף", "שכיר", "שכיר", "ואיצטריך", "ס\"ד", "אמינא", "מוכר", "עצמו", "הוא", "דלא", "עבד", "איסורא", "אבל", "מכרוהו", "ב\"ד", "דעבד", "איסורא", "אימא", "ניקנסיה", "קמ\"ל"]

def words : List String := paragraph15 ++ paragraph16
abbrev penalized (soldByCourt verseTeachesRelease : Bool) := soldByCourt && !verseTeachesRelease

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 30).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (term served : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 12).take 7 = ["שתים", "ושלש", "שנים", "לפני", "היובל", "שהיובל", "מוציאו"]) ∧
    (term = 6 → served = 3 → served < term) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 50).take 4 = ["דעבד", "איסורא", "אימא", "ניקנסיה"]) ∧
    (penalized true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SoldByTheCourtNotPenalized
