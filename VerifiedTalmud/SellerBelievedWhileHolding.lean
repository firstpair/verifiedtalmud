import VerifiedTalmud.Catalog
/-! 73b:15. The flag says whether he still holds it. Not believed. -/
namespace Talmud.SellerBelievedWhileHolding
open Catalog

def words : List String := ["נאמן", "בעל", "מקח", "לומר", "לזה", "מכרתי", "ולזה", "אין", "מכרתי", "במה", "דברים", "אמורים", "בזמן", "שמקחו", "בידו", "אבל", "אין", "מקחו", "בידו", "אינו", "נאמן"]

abbrev believed4210 (holds : Bool) : Bool := holds

theorem textualCase  :
    ((words.drop 12).take 3 = ["בזמן", "שמקחו", "בידו"]) ∧
    (believed4210 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["אבל", "אין", "מקחו", "בידו", "אינו", "נאמן"]) ∧
    (believed4210 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellerBelievedWhileHolding
