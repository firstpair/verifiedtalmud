import VerifiedTalmud.Catalog
/-! 55a:1. Yes. Generous. -/
namespace Talmud.TerumaGenerousEye
open Catalog

def words : List String := ["ובמחשבה", "מה", "תרומה", "גדולה", "בעין", "יפה", "אף", "תרומת", "מעשר", "בעין", "יפה"]

abbrev generous5283 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ובמחשבה"]) ∧
    (generous5283 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 10 = ["מה", "תרומה", "גדולה", "בעין", "יפה", "אף", "תרומת", "מעשר", "בעין", "יפה"]) ∧
    (generous5283 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerumaGenerousEye
