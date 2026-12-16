import VerifiedTalmud.Catalog
/-! 43a:1. The restrictive argument focuses on the purpose of construction. Mere protection from the water supplies no residential purpose. The first flag means that protection is the sole purpose. The second records intent at construction, independently of subsequent occupation. -/
namespace Talmud.WhyTheBoatHasWalls
open Catalog

def words : List String := ["להבריח", "מים", "עשויות"]

abbrev residential587 (waterOnly intendedDwelling : Bool) := !waterOnly && intendedDwelling

theorem textualCase (d : Bool) :
    ((words.drop 0).take 3 = ["להבריח", "מים", "עשויות"]) ∧
    (residential587 true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w d : Bool) :
    ((words.drop 0).take 3 = ["להבריח", "מים", "עשויות"]) ∧
    (residential587 w d = true ↔ w = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.WhyTheBoatHasWalls
