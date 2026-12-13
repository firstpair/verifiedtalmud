import VerifiedTalmud.Catalog
/-! 17b:4–6. Compare the ordinary lack-of-opportunity rule with the two exceptions linked to delaying offerings. Only a person who had time before the festival distinguishes the tests. Treat the festival eve as the only possible earlier opportunity. Excluding that day because it is the Sabbath changes the ordinary decision exactly when it was otherwise available. -/
namespace Talmud.TheEighthDayAndTheFestivalEve
open Catalog

def paragraph4 : List String := ["אמר", "ליה", "תנינא", "כל", "אלו", "שאמרו", "מותרין", "לגלח", "במועד", "בשלא", "היה", "להם", "פנאי", "אבל", "היה", "להם", "פנאי", "אסורים"]
def paragraph5 : List String := ["נזיר", "ומצורע", "אע\"פ", "שהיה", "להם", "פנאי", "מותרים", "שלא", "ישהו", "קרבנותיהן"]
def paragraph6 : List String := ["תנא", "הכהן", "והאבל", "מותרין", "בגילוח", "האי", "אבל", "היכי", "דמי", "אילימא", "שחל", "שמיני", "שלו", "בערב", "הרגל", "איבעי", "ליה", "לגלוחי", "בערב", "הרגל", "אלא", "שחל", "שמיני", "שלו", "להיות", "בשבת", "ערב", "הרגל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def allowed (exception timeAvailable : Bool) := exception || !timeAvailable

theorem textualCase (t : Bool) :
    ((words.drop 9).take 4 = ["בשלא", "היה", "להם", "פנאי"] ∧
     (words.drop 18).take 7 = ["נזיר", "ומצורע", "אע\"פ", "שהיה", "להם", "פנאי", "מותרים"]) ∧
    (allowed false t ≠ allowed true t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t s : Bool) :
    ((words.drop 38).take 5 = ["שחל", "שמיני", "שלו", "בערב", "הרגל"] ∧
     (words.drop 49).take 7 = ["שחל", "שמיני", "שלו", "להיות", "בשבת", "ערב", "הרגל"]) ∧
    (allowed false t ≠ allowed false (t && !s) ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.TheEighthDayAndTheFestivalEve
