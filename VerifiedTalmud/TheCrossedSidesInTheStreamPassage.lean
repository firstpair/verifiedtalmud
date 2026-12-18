import VerifiedTalmud.Catalog
/-! 69a:5–6. Compare only the literary pattern of the two accounts. The pair records strand count and whether the material is clay. No claim of efficacy is made. Represent the two sides by opposite Boolean values. Each hand corresponds to the opposite foot and the two assignments exhaust the sides. -/
namespace Talmud.TheCrossedSidesInTheStreamPassage
open Catalog

def paragraph5 : List String := ["ואי", "לא", "ניכתוב", "ליה", "הכי", "טעם", "דלי", "במי", "כסף", "טעם", "דלי", "במי", "פגם", "ואי", "לא", "ליתי", "עיקרא", "דאספסתא", "ואשלא", "דפורייא", "עתיקא", "וקורטסא", "ומוריקי", "וסומקא", "דלוליבא", "ונקלינהו", "בהדי", "הדדי", "וליתי", "גבבא", "דעמרא", "וניגדול", "תרתי", "פתילתא", "ולטמיש", "בחלא", "וניגדבל", "בקיטמא", "הדין", "וניתיב", "בנחיריה"]
def paragraph6 : List String := ["ואי", "לא", "ליחזי", "אמת", "המים", "דאזלת", "ממזרח", "כלפי", "מערב", "ונפסע", "וניקום", "חד", "כרעא", "להאי", "גיסא", "וחד", "כרעא", "להאי", "גיסא", "ונישקול", "טינא", "בידיה", "דימינא", "מתותי", "כרעא", "דשמאליה", "ובידיה", "דשמאלא", "מתותי", "כרעא", "דימיניה", "וניגדול", "תרתי", "פתילתא", "דעמרא", "וניטמיש", "בטינא", "וניתיב", "בנחיריה"]

def words : List String := paragraph5 ++ paragraph6
abbrev strands1296 (clay : Bool) := if clay then (2, true) else (2, false)
abbrev foot1296 (rightHand : Bool) := !rightHand

theorem textualCase  :
    ((words.drop 31).take 3 = ["וניגדול", "תרתי", "פתילתא"] ∧
     (words.drop 72).take 4 = ["וניגדול", "תרתי", "פתילתא", "דעמרא"]) ∧
    ((strands1296 true).1 = (strands1296 false).1 ∧ strands1296 true ≠ strands1296 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 62).take 10 = ["בידיה", "דימינא", "מתותי", "כרעא", "דשמאליה", "ובידיה", "דשמאלא", "מתותי", "כרעא", "דימיניה"]) ∧
    (foot1296 r ≠ r ∧ foot1296 (!r) = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheCrossedSidesInTheStreamPassage
