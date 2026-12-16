import VerifiedTalmud.Catalog
/-! 109b:6. Treat Levi and Judah as mutually exclusive tribal origins. The second description then contradicts the first if confined to the paternal line. The question tests a maternal reading of family alongside paternal Levite status. This is a proposed counterexample. -/
namespace Talmud.TheLeviteOfTheFamilyOfJudah
open Catalog

def words : List String := ["ומשפחת", "אם", "אינה", "קרויה", "משפחה", "והא", "כתיב", "(שופטים", "יז,", "ז)", "ויהי", "נער", "מבית", "לחם", "יהודה", "ממשפחת", "יהודה", "והוא", "לוי", "והוא", "גר", "שם", "הא", "גופא", "קשיא", "אמרת", "והוא", "לוי", "אלמא", "מלוי", "אתי", "ממשפחת", "יהודה", "אלמא", "מיהודה", "אתי", "אלא", "לאו", "דאבוה", "מלוי", "ואימיה", "מיהודה", "וקאמר", "ממשפחת", "יהודה"]

abbrev matches381 (fatherLevi motherJudah maternalAllowed : Bool) := fatherLevi && (if maternalAllowed then motherJudah else !fatherLevi)

theorem textualCase (f m : Bool) :
    ((words.drop 26).take 5 = ["והוא", "לוי", "אלמא", "מלוי", "אתי"] ∧
     (words.drop 31).take 5 = ["ממשפחת", "יהודה", "אלמא", "מיהודה", "אתי"]) ∧
    (matches381 f m false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (f m : Bool) :
    ((words.drop 36).take 9 = ["אלא", "לאו", "דאבוה", "מלוי", "ואימיה", "מיהודה", "וקאמר", "ממשפחת", "יהודה"]) ∧
    (matches381 f m true = true ↔ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.TheLeviteOfTheFamilyOfJudah
