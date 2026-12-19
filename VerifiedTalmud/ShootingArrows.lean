import VerifiedTalmud.Catalog
/-! 24a:1. Yes. It shoots arrows. -/
namespace Talmud.ShootingArrows
open Catalog

def words : List String := ["גירי", "קא", "משדייא:"]

abbrev arrows3705 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["גירי"]) ∧
    (arrows3705 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["קא", "משדייא:"]) ∧
    (arrows3705 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShootingArrows
