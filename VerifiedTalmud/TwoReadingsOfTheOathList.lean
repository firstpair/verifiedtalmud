import VerifiedTalmud.Catalog
/-! 105b:16. Restrict the comparison to liability inferred from the list alone. Shmuel takes inclusion as grounds for liability and the other report as grounds for exemption. Only listed oaths distinguish them. Attributing liability to this list requires both inclusion and the reading adopted by Shmuel. The model leaves liability on other grounds open. -/
namespace Talmud.TwoReadingsOfTheOathList
open Catalog

def words : List String := ["למאי", "הלכתא", "רב", "אמי", "אמר", "רבי", "חנינא", "לפטור", "ושמואל", "אמר", "לחיוב"]

def liability (shmuel listed : Bool) := if listed then shmuel else false

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["ושמואל"]) else
  false

theorem textualCase (listed : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 4 = ["לפטור", "ושמואל", "אמר", "לחיוב"]) ∧
    (liability true listed ≠ liability false listed ↔ listed = true) := by
  refine ⟨by decide, ?_⟩
  cases listed <;> decide

theorem consequence (view listed : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["למאי", "הלכתא"] ∧
     (words.drop 8).take 3 = ["ושמואל", "אמר", "לחיוב"]) ∧
    (liability view listed = true ↔ listed = true ∧ view = true) := by
  refine ⟨by decide, ?_⟩
  cases view <;> cases listed <;> decide

end Talmud.TwoReadingsOfTheOathList
