import VerifiedTalmud.Catalog
/-! 86b:4. Rav Kahana contrasts Yom Kippur at midnight with the earlier Festival watch. Times increase from the start of the night. A late removal meets a lower bound but differs from an exact appointment. The proof distinguishes the two timing constraints in the objection. -/
namespace Talmud.TheFestivalWatchAndMidnight
open Catalog

def words : List String := ["מתיב", "רב", "כהנא", "בכל", "יום", "תורם", "את", "המזבח", "מקרות", "הגבר", "או", "סמוך", "לו", "מלפניו", "[או]", "מאחריו", "ביום", "הכיפורים", "בחצות", "ברגלים", "באשמורת", "הראשונה", "ואי", "סלקא", "דעתך", "מחצות", "דאורייתא", "היכי", "מקדמינן", "(והיכי", "מאחרינן"]

abbrev after320 (midnight event : Nat) := midnight ≤ event

theorem textualCase (f m : Nat) :
    ((words.drop 0).take 3 = ["מתיב", "רב", "כהנא"] ∧
     (words.drop 16).take 6 = ["ביום", "הכיפורים", "בחצות", "ברגלים", "באשמורת", "הראשונה"]) ∧
    (f < m → after320 m m ∧ ¬ after320 m f) := by
  refine ⟨by decide, ?_⟩
  unfold after320
  omega

theorem consequence (m t : Nat) :
    ((words.drop 22).take 9 = ["ואי", "סלקא", "דעתך", "מחצות", "דאורייתא", "היכי", "מקדמינן", "(והיכי", "מאחרינן"]) ∧
    (m < t → after320 m t ∧ t ≠ m) := by
  refine ⟨by decide, ?_⟩
  unfold after320
  omega

end Talmud.TheFestivalWatchAndMidnight
