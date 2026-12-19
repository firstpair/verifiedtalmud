import VerifiedTalmud.Catalog
/-! 85b:18. Asked. And blood. -/
namespace Talmud.FleshAndBlood
open Catalog

def words : List String := ["אי", "בשר", "ודם"]

abbrev asked3897 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אי"]) ∧
    (asked3897 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בשר", "ודם"]) ∧
    (asked3897 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FleshAndBlood
