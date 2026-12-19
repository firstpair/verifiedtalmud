import VerifiedTalmud.Catalog
/-! 38a:1. Yes. Mere support. -/
namespace Talmud.MereSupport
open Catalog

def words : List String := ["אלא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

abbrev rabbinic3712 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אלא", "מדרבנן"]) ∧
    (rabbinic3712 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["וקרא", "אסמכתא", "בעלמא"]) ∧
    (rabbinic3712 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MereSupport
