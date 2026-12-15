import VerifiedTalmud.Catalog
/-! 45a:20. Model the aligned explanation with one entry of degree one for each layer beneath the person in the stated case. Use the comparison to upper bedding to assign first-degree status. Compare food and drink with persons and vessels, under the conditions of the passage. -/
namespace Talmud.DegreeAcrossLayersOfBedding
open Catalog

def words : List String := ["ומטמא", "בנדה", "לטמא", "משכב", "תחתון", "כעליון"]

abbrev affectedLayers (layers : Nat) := List.replicate layers 1
abbrev transmits (primary foodOrDrink : Bool) := primary || foodOrDrink

theorem textualCase (n : Nat) :
    ((words.drop 2).take 3 = ["לטמא", "משכב", "תחתון"]) ∧
    ((affectedLayers n).length = n) := by
  refine ⟨by decide, ?_⟩
  simp [affectedLayers]

theorem consequence (f : Bool) :
    ((words.drop 5).take 1 = ["כעליון"]) ∧
    (transmits false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DegreeAcrossLayersOfBedding
