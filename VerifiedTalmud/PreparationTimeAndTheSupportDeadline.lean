import VerifiedTalmud.Catalog
/-! 57a:10. Count whole months from the demand in the first case. The same allowance applies to either party. Count days separately from the monthly case. Assuming the marriage has not occurred and the mishnah’s other conditions hold, the obligation begins exactly at the boundary. -/
namespace Talmud.PreparationTimeAndTheSupportDeadline
open Catalog

def words : List String := ["מתני׳", "נותנין", "לבתולה", "שנים", "עשר", "חודש", "משתבעה", "הבעל", "לפרנס", "את", "עצמה", "וכשם", "שנותנין", "לאשה", "כך", "נותנין", "לאיש", "לפרנס", "את", "עצמו", "ולאלמנה", "שלשים", "יום", "הגיע", "זמן", "ולא", "נישאו", "אוכלות", "משלו", "ואוכלות", "בתרומה"]

abbrev due155 (request allowance now : Nat) := request + allowance ≤ now

theorem textualCase (r : Nat) :
    ((words.drop 3).take 5 = ["שנים", "עשר", "חודש", "משתבעה", "הבעל"] ∧
     (words.drop 11).take 6 = ["וכשם", "שנותנין", "לאשה", "כך", "נותנין", "לאיש"]) ∧
    (¬ due155 r 12 (r+11) ∧ due155 r 12 (r+12)) := by
  refine ⟨by decide, ?_⟩
  unfold due155; omega

theorem consequence (r t : Nat) :
    ((words.drop 20).take 3 = ["ולאלמנה", "שלשים", "יום"] ∧
     (words.drop 23).take 6 = ["הגיע", "זמן", "ולא", "נישאו", "אוכלות", "משלו"]) ∧
    ((¬ due155 r 30 t ∧ due155 r 30 (t+1)) ↔ t = r+29) := by
  refine ⟨by decide, ?_⟩
  unfold due155; omega

end Talmud.PreparationTimeAndTheSupportDeadline
