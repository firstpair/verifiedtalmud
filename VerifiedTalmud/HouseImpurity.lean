import VerifiedTalmud.Catalog
/-! 4a:1. Of. His household. -/
namespace Talmud.HouseImpurity
open Catalog

def words : List String := ["לטומאת", "ביתו"]

abbrev house5445 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לטומאת"]) ∧
    (house5445 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["ביתו"]) ∧
    (house5445 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseImpurity
