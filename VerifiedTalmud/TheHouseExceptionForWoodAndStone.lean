import VerifiedTalmud.Catalog
/-! 8a:1. Use true for stone and false for wood. Compare only the ordinary materials and the exceptional house case in the aligned explanation. Fix one material. A rule ignoring the setting would have to make the same prediction in both settings. -/
namespace Talmud.TheHouseExceptionForWoodAndStone
open Catalog

def words : List String := ["דהא", "עצים", "ואבנים", "בעלמא", "לא", "מטמאו", "והכא", "מטמאו"]

abbrev susceptible (houseCase : Bool) (stone : Bool) := if stone then houseCase else houseCase

theorem textualCase (s : Bool) :
    ((words.drop 0).take 6 = ["דהא", "עצים", "ואבנים", "בעלמא", "לא", "מטמאו"] ∧
     (words.drop 6).take 2 = ["והכא", "מטמאו"]) ∧
    (susceptible false s = false ∧ susceptible true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 1).take 7 = ["עצים", "ואבנים", "בעלמא", "לא", "מטמאו", "והכא", "מטמאו"]) ∧
    (¬ ∃ prediction : Bool, prediction = susceptible false s ∧ prediction = susceptible true s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheHouseExceptionForWoodAndStone
