import VerifiedTalmud.Catalog
/-! 66a:17–18. The flag marks an object one leans on with full weight. The elders’ walking stick is pure of all impurity, so, Abaye infers, what one does not lean on fully cannot become impure by treading. Rava distinguishes the case of the stick, so the proof holds for Abaye but not for him. -/
namespace Talmud.WalkingStickOfTheElderly
open Catalog

def paragraph17 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "מקל", "של", "זקנים", "טהור", "מכלום"]
def paragraph18 : List String := ["ורבא", "התם"]

def words : List String := paragraph17 ++ paragraph18
abbrev treadingImpure (leansFullWeight : Bool) : Bool := leansFullWeight
abbrev acceptsProof (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["מקל", "של", "זקנים", "טהור", "מכלום"]) ∧
    (treadingImpure false = false ∧ treadingImpure true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 2 = ["ורבא", "התם"]) ∧
    (acceptsProof «abaye» = true ∧ acceptsProof «rava» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalkingStickOfTheElderly
