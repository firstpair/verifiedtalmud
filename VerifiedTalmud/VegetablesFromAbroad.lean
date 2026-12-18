import VerifiedTalmud.Catalog
/-! 53b:1. The flag says whether vegetables are imported. Forbidden. -/
namespace Talmud.VegetablesFromAbroad
open Catalog

def words : List String := ["לא", "שנו", "אלא", "במקום", "שאין", "מביאין", "ירק", "מחוצה", "לארץ", "לארץ", "אבל", "במקום", "שמביאין", "ירק", "מחוצה", "לארץ", "לארץ", "אסור"]

abbrev permitted3253 (imported : Bool) : Bool := !imported

theorem textualCase  :
    ((words.drop 0).take 10 = ["לא", "שנו", "אלא", "במקום", "שאין", "מביאין", "ירק", "מחוצה", "לארץ", "לארץ"]) ∧
    (permitted3253 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["אבל", "במקום", "שמביאין", "ירק", "מחוצה", "לארץ", "לארץ", "אסור"]) ∧
    (permitted3253 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VegetablesFromAbroad
