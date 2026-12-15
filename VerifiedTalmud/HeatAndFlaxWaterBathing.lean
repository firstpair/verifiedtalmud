import VerifiedTalmud.Catalog
/-! 18b:1. Treat ordinary water as a baseline and the stated heat as sufficient even for soaking water. Restrict the model to these two reasons for plausibility. Other motives remain open. -/
namespace Talmud.HeatAndFlaxWaterBathing
open Catalog

def words : List String := ["בשרב", "ורוחץ", "אפילו", "במי", "משרה"]

abbrev plausibleBath (heat flax : Bool) := !flax || heat

theorem textualCase (f : Bool) :
    ((words.drop 0).take 5 = ["בשרב", "ורוחץ", "אפילו", "במי", "משרה"]) ∧
    (plausibleBath true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 2).take 3 = ["אפילו", "במי", "משרה"]) ∧
    (plausibleBath false f ≠ plausibleBath true f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HeatAndFlaxWaterBathing
