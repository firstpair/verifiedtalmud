import VerifiedTalmud.Catalog
/-! 92a:2. Only immersion varies. Assume all other conditions met. Under Beit Hillel same-day immersion cannot complete the longer purification. -/
namespace Talmud.ConversionOnTheEveAndTheEveningMeal
open Catalog

def words : List String := ["גר", "שנתגייר", "בע\"פ", "ב\"ש", "אומרים", "טובל", "ואוכל", "את", "פסחו", "לערב", "וב\"ה", "אומרים", "הפורש", "מן", "הערלה", "כפורש", "מן", "הקבר:"]

abbrev tonight (hillel immersed : Bool) := !hillel && immersed

theorem textualCase (i : Bool) :
    ((words.drop 3).take 7 = ["ב\"ש", "אומרים", "טובל", "ואוכל", "את", "פסחו", "לערב"]) ∧
    (tonight false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 10).take 8 = ["וב\"ה", "אומרים", "הפורש", "מן", "הערלה", "כפורש", "מן", "הקבר:"]) ∧
    ((tonight true i ≠ tonight false i) ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ConversionOnTheEveAndTheEveningMeal
