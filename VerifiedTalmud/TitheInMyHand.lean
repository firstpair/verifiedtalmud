import VerifiedTalmud.Catalog
/-! 30b:7. The flag says whether he stated a measure. Then there is concern. -/
namespace Talmud.TitheInMyHand
open Catalog

def words : List String := ["ת\"ר", "ישראל", "שאמר", "ללוי", "מעשר", "יש", "לך", "בידי", "אין", "חוששין", "לתרומת", "מעשר", "שבו", "כור", "מעשר", "יש", "לך", "בידי", "חוששין", "לתרומת", "מעשר", "שבו"]

abbrev concern2631 (measured : Bool) : Bool := measured

theorem textualCase  :
    ((words.drop 4).take 9 = ["מעשר", "יש", "לך", "בידי", "אין", "חוששין", "לתרומת", "מעשר", "שבו"]) ∧
    (concern2631 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 9 = ["כור", "מעשר", "יש", "לך", "בידי", "חוששין", "לתרומת", "מעשר", "שבו"]) ∧
    (concern2631 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitheInMyHand
