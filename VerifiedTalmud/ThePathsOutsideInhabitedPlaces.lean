import VerifiedTalmud.Catalog
/-! 113a:1. The preceding question concerns Abaye’s decree about inhabited places. The narrative distinguishes paths by the city from the inhabited area itself. The account explains the appearances as retrieval of escaped horses. With sightings conceded, the objection turns entirely on classifying their location. -/
namespace Talmud.ThePathsOutsideInhabitedPlaces
open Catalog

def words : List String := ["גזייתא", "נינהו", "דשמטי", "סוסיא", "ואתו", "דברי", "להו"]

abbrev contradiction795 (inside sighting : Bool) := inside && sighting

theorem textualCase (s : Bool) :
    ((words.drop 0).take 2 = ["גזייתא", "נינהו"]) ∧
    (contradiction795 false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    ((words.drop 2).take 5 = ["דשמטי", "סוסיא", "ואתו", "דברי", "להו"]) ∧
    (contradiction795 i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ThePathsOutsideInhabitedPlaces
