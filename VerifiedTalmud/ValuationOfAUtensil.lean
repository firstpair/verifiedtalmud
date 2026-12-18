import VerifiedTalmud.Catalog
/-! 15a:1. The flag says whether the object is a utensil, which has no valuation. He knows a utensil has no valuation, so he meant money. -/
namespace Talmud.ValuationOfAUtensil
open Catalog

def words : List String := ["האומר", "ערך", "כלי", "זה", "עלי", "נותן", "דמיו", "מ\"ט", "אדם", "יודע", "שאין", "ערך", "לכלי", "וגמר", "ואמר", "לשום", "דמים", "משום", "הכי", "נותן", "דמיו", "האי", "ערכין", "המטלטלין", "ערכין", "של", "מטלטלין", "מיבעיא", "ליה", "תני", "ערכין", "של", "מטלטלין"]

abbrev givesValue2553 (utensil : Bool) : Bool := utensil

theorem textualCase  :
    ((words.drop 0).take 7 = ["האומר", "ערך", "כלי", "זה", "עלי", "נותן", "דמיו"]) ∧
    (givesValue2553 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["אדם", "יודע", "שאין", "ערך", "לכלי", "וגמר", "ואמר", "לשום", "דמים"]) ∧
    (givesValue2553 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ValuationOfAUtensil
