import VerifiedTalmud.Catalog
/-! 22b:18. Combine both sums for the offering. To gift offerings. -/
namespace Talmud.BlemishedSinOfferingFound
open Catalog

def words : List String := ["המפריש", "חטאת", "ואבדה", "והפריש", "מעות", "תחתיה", "ולא", "הספיק", "ליקח", "מהן", "חטאת", "עד", "שנמצא", "חטאתו", "והרי", "היא", "בעלת", "מום", "תימכר", "ויביא", "מאלו", "ומאלו", "חטאת", "והשאר", "יפלו", "לנדבה"]

abbrev surplus3040 (combined cost : Nat) : Nat := combined - cost

theorem textualCase  :
    ((words.drop 18).take 5 = ["תימכר", "ויביא", "מאלו", "ומאלו", "חטאת"]) ∧
    (surplus3040 10 7 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["והשאר", "יפלו", "לנדבה"]) ∧
    (surplus3040 7 7 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedSinOfferingFound
