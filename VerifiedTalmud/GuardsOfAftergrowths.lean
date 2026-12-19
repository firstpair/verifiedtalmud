import VerifiedTalmud.Catalog
/-! 84a:4. Aftergrowths. From chamber. -/
namespace Talmud.GuardsOfAftergrowths
open Catalog

def words : List String := ["תנן", "התם", "שומרי", "ספיחין", "בשביעית", "נוטלין", "שכרן", "מתרומת", "הלשכה"]

abbrev paid5029 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 3 = ["שומרי", "ספיחין", "בשביעית"]) ∧
    (paid5029 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["נוטלין", "שכרן", "מתרומת", "הלשכה"]) ∧
    (paid5029 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuardsOfAftergrowths
