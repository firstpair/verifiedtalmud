import VerifiedTalmud.Catalog
import VerifiedTalmud.EggBulkForFoodImpurity
/-! 79b:11. The baraita attributed to Rabbi Yehuda HaNasi continues at 80a:1. The model uses the egg measure identified in 80a:3 for the exception to the olive measure. Treat food impurity and Yom Kippur as separate exceptional contexts. The comparison is about the departure from the usual measure, without equating an egg and a date. -/
namespace Talmud.RabbiAndTheExceptionalEatingMeasures
open Catalog

def words : List String := ["תניא", "רבי", "אומר"]

abbrev measure1388 := Talmud.EggBulkForFoodImpurity.measureIs
abbrev opening1388 := Talmud.EggBulkForFoodImpurity.paragraph1.take 7

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["תניא", "רבי", "אומר"]) ∧
    (opening1388 = ["כל","השיעורין","כולן","בכזית","חוץ","מטומאת","אוכלין"] ∧ measure1388 true false = "egg" ∧ measure1388 false false = "olive") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f y : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 2 = ["רבי", "אומר"]) ∧
    (measure1388 f y = "olive" ↔ f = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases y <;> decide

end Talmud.RabbiAndTheExceptionalEatingMeasures
