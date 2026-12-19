import VerifiedTalmud.Catalog
/-! 77a:7. Yes. Yes. -/
namespace Talmud.ShabbatItWasAskedOfThem
open Catalog

def words : List String := ["איבעי'", "להו"]

abbrev asked4969 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איבעי'"]) ∧
    (asked4969 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["להו"]) ∧
    (asked4969 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShabbatItWasAskedOfThem
