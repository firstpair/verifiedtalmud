import VerifiedTalmud.Catalog
/-! 111a:16. The flag says whether the shadow falls westward, at the month’s end. There is no concern. -/
namespace Talmud.ShadowOfTheMoon
open Catalog

def words : List String := ["ובצילה", "של", "לבנה", "לא", "אמרן", "אלא", "במערבה", "אבל", "במדינחתא", "לית", "לן", "בה"]

abbrev danger2431 (west : Bool) : Bool := west

theorem textualCase  :
    ((words.drop 0).take 7 = ["ובצילה", "של", "לבנה", "לא", "אמרן", "אלא", "במערבה"]) ∧
    (danger2431 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["אבל", "במדינחתא", "לית", "לן", "בה"]) ∧
    (danger2431 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShadowOfTheMoon
