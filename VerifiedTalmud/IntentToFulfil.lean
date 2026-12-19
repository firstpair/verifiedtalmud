import VerifiedTalmud.Catalog
/-! 28b:3–4. To proofread. The flag says whether intended. -/
namespace Talmud.IntentToFulfil
open Catalog

def paragraph3 : List String := ["לא", "לקרות", "לקרות", "הא", "קא", "קרי", "בקורא", "להגיה"]
def paragraph4 : List String := ["ת\"ש", "היה", "עובר", "אחורי", "בית", "הכנסת", "או", "שהיה", "ביתו", "סמוך", "לבית", "הכנסת", "ושמע", "קול", "שופר", "או", "קול", "מגילה", "אם", "כוון", "לבו", "יצא", "ואם", "לאו", "לא", "יצא", "מאי", "לאו", "אם", "כוון", "לבו", "לצאת"]

def words : List String := paragraph3 ++ paragraph4
abbrev fulfilled4778 (intended : Bool) : Bool := intended

theorem textualCase  :
    ((words.drop 3).take 5 = ["הא", "קא", "קרי", "בקורא", "להגיה"]) ∧
    (fulfilled4778 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 8 = ["אם", "כוון", "לבו", "יצא", "ואם", "לאו", "לא", "יצא"]) ∧
    (fulfilled4778 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntentToFulfil
