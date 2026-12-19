import VerifiedTalmud.Catalog
/-! 94b:1. An agent. Measure for measure. -/
namespace Talmud.PunishedThroughAnAgent
open Catalog

def words : List String := ["ע\"י", "שליח", "נפרע", "הקב\"ה", "ממנו", "ע\"י", "שליח"]

abbrev measureForMeasure3620 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ע\"י", "שליח"]) ∧
    (measureForMeasure3620 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["נפרע", "הקב\"ה", "ממנו"]) ∧
    (measureForMeasure3620 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PunishedThroughAnAgent
