import VerifiedTalmud.Catalog
/-! 68a:18. The flag says whether the provinces. In the Temple. -/
namespace Talmud.OmerPermitsTheProvinces
open Catalog

def words : List String := ["העומר", "היה", "מתיר", "במדינה", "ושתי", "הלחם", "במקדש", "למצוה"]

abbrev permits4214 (provinces : Bool) : Bool := provinces

theorem textualCase  :
    ((words.drop 0).take 4 = ["העומר", "היה", "מתיר", "במדינה"]) ∧
    (permits4214 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ושתי", "הלחם", "במקדש", "למצוה"]) ∧
    (permits4214 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OmerPermitsTheProvinces
