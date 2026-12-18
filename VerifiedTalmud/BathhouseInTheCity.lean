import VerifiedTalmud.Catalog
/-! 75b:1. The flags say whether the blemish is hidden and whether there is a bathhouse. No. -/
namespace Talmud.BathhouseInTheCity
open Catalog

def words : List String := ["אבל", "במומין", "שבגלוי", "אינו", "יכול", "לטעון", "ואם", "יש", "מרחץ", "באותה", "העיר", "אף", "מומין", "שבסתר", "אינו", "יכול", "לטעון", "מפני", "שהוא", "בודקה", "בקרובותיו:"]

abbrev claim2918 (hidden bathhouse : Bool) : Bool := hidden && !bathhouse

theorem textualCase  :
    ((words.drop 0).take 6 = ["אבל", "במומין", "שבגלוי", "אינו", "יכול", "לטעון"]) ∧
    (claim2918 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 11 = ["ואם", "יש", "מרחץ", "באותה", "העיר", "אף", "מומין", "שבסתר", "אינו", "יכול", "לטעון"]) ∧
    (claim2918 true true = false ∧ claim2918 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BathhouseInTheCity
