import VerifiedTalmud.Catalog
/-! 24a:6. The second pair places the witnesses elsewhere at the relevant time. Assuming the proposed reading, Rabbi Meir releases the provisional offering on that ground. The aligned objection identifies Rabbi Meir and the Rabbis. The latter do not release the provisional offering on this ground. The comparison remains a question. -/
namespace Talmud.DiscreditedWitnessesAndTheProvisionalOffering
open Catalog

def words : List String := ["אלא", "לאו", "בעדי", "הזמה", "ודכוותיה", "גבי", "אשם", "תלוי", "בעדי", "הזמה", "ופליגי"]

abbrev released631 (meir discredited : Bool) := meir && discredited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["ופליגי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["אלא", "לאו", "בעדי", "הזמה"] ∧
     (words.drop 4).take 6 = ["ודכוותיה", "גבי", "אשם", "תלוי", "בעדי", "הזמה"]) ∧
    (released631 true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 1 = ["ופליגי"]) ∧
    (released631 true d ≠ released631 false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DiscreditedWitnessesAndTheProvisionalOffering
