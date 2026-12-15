import VerifiedTalmud.Catalog
/-! 6b:9. For this communal service model Rav Nahman’s alternate report as admitting each available class. Compare availability of impure priests for service with a policy that admits them only in the absence of pure priests. -/
namespace Talmud.MixedPriestlyFamilyInTheSecondReport
open Catalog

def words : List String := ["איכא", "דאמרי", "אפי'", "היכא", "דאיכא", "טהורין", "וטמאין", "בההוא", "בית", "אב", "פליג", "רב", "נחמן", "ואמר", "עבדי", "נמי", "טמאין"]

abbrev availableClasses (pure impure : Bool) := (pure,impure)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 11).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 10 = ["איכא", "דאמרי", "אפי'", "היכא", "דאיכא", "טהורין", "וטמאין", "בההוא", "בית", "אב"] ∧
     (words.drop 10).take 7 = ["פליג", "רב", "נחמן", "ואמר", "עבדי", "נמי", "טמאין"]) ∧
    (availableClasses true true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 7 = ["פליג", "רב", "נחמן", "ואמר", "עבדי", "נמי", "טמאין"]) ∧
    ((availableClasses p i).2 ≠ (i && !p) ↔ p = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.MixedPriestlyFamilyInTheSecondReport
