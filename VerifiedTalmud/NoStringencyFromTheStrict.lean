import VerifiedTalmud.Catalog
/-! 40a:1. The flag says whether it would add stringency from a stricter case. It would be stringent on the lenient case. -/
namespace Talmud.NoStringencyFromTheStrict
open Catalog

def words : List String := ["שאין", "דנין", "קל", "מחמור", "להחמיר", "עליו"]

abbrev derive2865 (stringentFromStricter : Bool) : Bool := !stringentFromStricter

theorem textualCase  :
    ((words.drop 0).take 4 = ["שאין", "דנין", "קל", "מחמור"]) ∧
    (derive2865 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["להחמיר", "עליו"]) ∧
    (derive2865 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoStringencyFromTheStrict
