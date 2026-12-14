import VerifiedTalmud.Catalog
/-! 93a:13–14. One lives in each outer courtyard and two in the middle one. One lives in each outer courtyard and one middle resident joins it. -/
namespace Talmud.ThreeCourtyardsFiveResidents
open Catalog

def paragraph13 : List String := ["איבעיא", "להו", "אחד", "בזה", "ואחד", "בזה", "ושנים", "באמצעי", "מהו", "אי", "להכא", "נפקי", "תלתא", "הוו", "ואי", "להכא", "נפקי", "תלתא", "הוו"]
def paragraph14 : List String := ["או", "דילמא", "חד", "להכא", "נפיק", "וחד", "להכא", "נפיק"]

def words : List String := paragraph13 ++ paragraph14


theorem textualCase (outer middle : Nat) :
    ((words.drop 9).take 5 = ["אי", "להכא", "נפקי", "תלתא", "הוו"]) ∧
    (outer = 1 → middle = 2 → outer + middle = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (outer joins : Nat) :
    ((words.drop 19).take 8 = ["או", "דילמא", "חד", "להכא", "נפיק", "וחד", "להכא", "נפיק"]) ∧
    (outer = 1 → joins = 1 → outer + joins = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeCourtyardsFiveResidents
