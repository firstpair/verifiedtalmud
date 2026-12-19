import VerifiedTalmud.Catalog
/-! 45a:1. On bench. Double colonnade. -/
namespace Talmud.DoubleColonnade
open Catalog

def words : List String := ["וכי", "לייבשן", "הוא", "צריך", "אלא", "אימא", "על", "גב", "האיצטבא", "אמר", "רחבא", "אמר", "(רב)", "יהודה", "הר", "הבית", "סטיו", "כפול", "היה", "סטיו", "לפנים", "מסטיו:"]

abbrev double5440 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["אלא", "אימא", "על", "גב", "האיצטבא"]) ∧
    (double5440 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["הר", "הבית", "סטיו", "כפול", "היה"]) ∧
    (double5440 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubleColonnade
