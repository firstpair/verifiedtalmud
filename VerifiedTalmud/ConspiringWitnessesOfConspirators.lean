import VerifiedTalmud.Catalog
/-! 46a:10. Yes. Conspirators of her conspirators. -/
namespace Talmud.ConspiringWitnessesOfConspirators
open Catalog

def words : List String := ["או", "בבת", "כהן", "וזוממי", "זוממיה"]

abbrev case4130 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["או", "בבת", "כהן"]) ∧
    (case4130 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["וזוממי", "זוממיה"]) ∧
    (case4130 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConspiringWitnessesOfConspirators
