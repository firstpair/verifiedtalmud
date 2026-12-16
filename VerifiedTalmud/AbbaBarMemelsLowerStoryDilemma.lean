import VerifiedTalmud.Catalog
/-! 116b:21. The page identifies the questioner. On 117a the upper resident’s right to move downstairs is assumed in both alternatives. Coordinates represent that resident and the owner. Using the two possibilities continued on 117a, only the owner’s continued occupancy distinguishes them. No resolution is presumed. -/
namespace Talmud.AbbaBarMemelsLowerStoryDilemma
open Catalog

def words : List String := ["בעי", "ר'", "אבא", "בר", "ממל"]

abbrev occupants152 (exclusiveUse : Bool) := (true,!exclusiveUse)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 1).take 4 = ["ר'", "אבא", "בר", "ממל"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 0).take 5 = ["בעי", "ר'", "אבא", "בר", "ממל"]) ∧
    (words.head? = some "בעי" ∧ (occupants152 true).1 = true ∧ (occupants152 false).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 1).take 4 = ["ר'", "אבא", "בר", "ממל"]) ∧
    ((occupants152 e).1 = (occupants152 (!e)).1 ∧ (occupants152 e).2 ≠ (occupants152 (!e)).2) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AbbaBarMemelsLowerStoryDilemma
