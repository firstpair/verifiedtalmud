import VerifiedTalmud.Catalog
/-! 90b:3. The account locates the encounter at her courtyard and gives the value of the oil in the jug before reporting her action. The first is linked to uncovering and the second to placing her hand. No inference about damages or waiver follows from this order alone. -/
namespace Talmud.TheSmallQuantityOfOilAndTheNarratedResponse
open Catalog

def words : List String := ["שמרה", "עומדת", "על", "פתח", "חצרה", "ושבר", "את", "הכד", "בפניה", "ובו", "כאיסר", "שמן", "גילתה", "את", "ראשה", "והיתה", "מטפחת", "ומנחת", "ידה", "על", "ראשה"]

abbrev before75 (a b : String) := words.idxOf a < words.idxOf b ∧ words.idxOf b < words.length

theorem textualCase  :
    ((words.drop 0).take 12 = ["שמרה", "עומדת", "על", "פתח", "חצרה", "ושבר", "את", "הכד", "בפניה", "ובו", "כאיסר", "שמן"]) ∧
    (before75 "חצרה" "ושבר" ∧ before75 "הכד" "כאיסר" ∧ before75 "כאיסר" "שמן") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 9 = ["גילתה", "את", "ראשה", "והיתה", "מטפחת", "ומנחת", "ידה", "על", "ראשה"]) ∧
    (words.count "ראשה" = 2 ∧ before75 "גילתה" "ראשה" ∧ before75 "ראשה" "ידה" ∧ words.getLast? = some "ראשה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSmallQuantityOfOilAndTheNarratedResponse
