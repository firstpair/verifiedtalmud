import VerifiedTalmud.Catalog
/-! 75b:8. Gathered. Karet. -/
namespace Talmud.OliveFromAllLeavened
open Catalog

def words : List String := ["וכי", "תימא", "הכי", "נמי", "והתניא", "ליקט", "מכולן", "כזית", "ואכלו", "אם", "חמץ", "הוא", "ענוש", "כרת", "אם", "מצה", "הוא", "אדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח"]

abbrev karet5678 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 4 = ["ליקט", "מכולן", "כזית", "ואכלו"]) ∧
    (karet5678 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["אם", "חמץ", "הוא", "ענוש", "כרת"]) ∧
    (karet5678 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OliveFromAllLeavened
