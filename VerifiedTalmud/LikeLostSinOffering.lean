import VerifiedTalmud.Catalog
/-! 112a:5. To what. Found. -/
namespace Talmud.LikeLostSinOffering
open Catalog

def words : List String := ["למה", "הדבר", "דומה", "למפריש", "חטאתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "ואחר", "כך", "נמצאת", "הראשונה:"]

abbrev found5498 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["למה", "הדבר", "דומה"]) ∧
    (found5498 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["ואחר", "כך", "נמצאת", "הראשונה:"]) ∧
    (found5498 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeLostSinOffering
