import VerifiedTalmud.Catalog
/-! 23b:17. May bundle. May not. -/
namespace Talmud.TefillinWithCoins
open Catalog

def words : List String := ["תני", "חדא", "צורר", "אדם", "תפיליו", "עם", "מעותיו", "באפרקסותו", "ותניא", "אידך", "לא", "יצור"]

abbrev disputed4929 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["צורר", "אדם", "תפיליו", "עם", "מעותיו"]) ∧
    (disputed4929 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["ותניא", "אידך", "לא", "יצור"]) ∧
    (disputed4929 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TefillinWithCoins
