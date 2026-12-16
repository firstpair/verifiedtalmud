import VerifiedTalmud.Catalog
/-! 14a:18. In the sacrificial reckoning the following night belongs to the preceding day. The preceding paragraph distinguishes the verse covering that night from the verse for the next day. Put the night first in the result. In the proposed readings taken separately, each verse leaves one time unaccounted for. Joint coverage requires the two permissions together. -/
namespace Talmud.TheNightAndTheFollowingDay
open Catalog

def words : List String := ["ומאי", "שנא", "משום", "דבקדשים", "לילה", "הולך", "אחר", "היום", "צריכי"]

abbrev covered935 (dayVerse nightVerse : Bool) := (nightVerse,dayVerse)

theorem textualCase (day : Bool) :
    ((words.drop 2).take 6 = ["משום", "דבקדשים", "לילה", "הולך", "אחר", "היום"]) ∧
    (covered935 day true = (true,false) ↔ day = false) := by
  refine ⟨by decide, ?_⟩
  cases day <;> decide

theorem consequence (day night : Bool) :
    ((words.drop 8).take 1 = ["צריכי"]) ∧
    (covered935 day night = (true,true) ↔ day = true ∧ night = true) := by
  refine ⟨by decide, ?_⟩
  cases day <;> cases night <;> decide

end Talmud.TheNightAndTheFollowingDay
