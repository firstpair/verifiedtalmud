import VerifiedTalmud.Catalog
/-! 79b:18. Count days available before the event within its thirty-day preparation window. Apply the same window to the Festival and the son’s wedding. A purchase made after the window opens shares its deadline. Count elapsed days from the opening of the window. -/
namespace Talmud.CommonDeadlineForSmallLivestock
open Catalog

def words : List String := ["ואף", "על", "פי", "שאמרו", "אין", "מגדלין", "בהמה", "דקה", "אבל", "משהה", "הוא", "קודם", "לרגל", "שלשים", "יום", "וקודם", "משתה", "בנו", "ל'", "יום", "ובלבד", "שלא", "ישהה", "את", "האחרונה", "שלשים", "יום"]

abbrev permittedDays (daysBefore : Nat) := min 30 daysBefore

theorem textualCase (d : Nat) :
    ((words.drop 8).take 12 = ["אבל", "משהה", "הוא", "קודם", "לרגל", "שלשים", "יום", "וקודם", "משתה", "בנו", "ל'", "יום"]) ∧
    (permittedDays d = 30 ↔ 30 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold permittedDays; omega

theorem consequence (e : Nat) :
    ((words.drop 20).take 7 = ["ובלבד", "שלא", "ישהה", "את", "האחרונה", "שלשים", "יום"]) ∧
    (0 < e → e ≤ 30 → permittedDays (30-e) + e = 30 ∧ permittedDays (30-e) < 30) := by
  refine ⟨by decide, ?_⟩
  unfold permittedDays; omega

end Talmud.CommonDeadlineForSmallLivestock
