import VerifiedTalmud.Catalog
/-! 60a:14. Count completed months from birth as clarified on 60b. This is the first position, attributed there to Rabbi Meir. Both are subject to the same interval. Its expiry does not decide other impediments or the alternative opinion. -/
namespace Talmud.TheNursingWidowsFirstTimeLimit
open Catalog

def words : List String := ["תנו", "רבנן", "מינקת", "שמת", "בעלה", "בתוך", "עשרים", "וארבעה", "חדש", "הרי", "זו", "לא", "תתארס", "ולא", "תינשא"]

abbrev remaining428 (months : Nat) := 24 - months

theorem textualCase (m : Nat) :
    ((words.drop 2).take 7 = ["מינקת", "שמת", "בעלה", "בתוך", "עשרים", "וארבעה", "חדש"]) ∧
    (m < 24 → m + remaining428 m = 24) := by
  refine ⟨by decide, ?_⟩
  unfold remaining428
  omega

theorem consequence (m : Nat) :
    ((words.drop 9).take 6 = ["הרי", "זו", "לא", "תתארס", "ולא", "תינשא"]) ∧
    (0 < remaining428 m ↔ m < 24) := by
  refine ⟨by decide, ?_⟩
  unfold remaining428
  omega

end Talmud.TheNursingWidowsFirstTimeLimit
