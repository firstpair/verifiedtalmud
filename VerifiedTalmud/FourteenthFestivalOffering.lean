import VerifiedTalmud.Catalog
/-! 8a:1. Yes. Not from the Torah. -/
namespace Talmud.FourteenthFestivalOffering
open Catalog

def words : List String := ["אלמא", "קסבר", "חגיגת", "ארבעה", "עשר", "לאו", "דאורייתא"]

abbrev torah4012 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["אלמא", "קסבר"]) ∧
    (torah4012 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["חגיגת", "ארבעה", "עשר", "לאו", "דאורייתא"]) ∧
    (torah4012 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourteenthFestivalOffering
