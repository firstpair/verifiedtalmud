import VerifiedTalmud.Catalog
/-! 66b:7–8. The first flag marks hides belonging to a householder, the second that their owner intends to use them as they are. For a householder intention suffices; a tanner’s hides need further work. Abaye raises this against Rav Yosef (rav-yosef-b-chiyya). Householder’s hides with intention (true) become susceptible; a tanner’s (false) do not, since he intends to sell them after processing. -/
namespace Talmud.IntentionOverHidesOfHouseholderAndTanner
open Catalog

def paragraph7 : List String := ["איתיביה", "אביי", "לרב", "יוסף", "עורות", "של", "בעל", "הבית", "מחשבה", "מטמאתן"]
def paragraph8 : List String := ["ושל", "עבדן", "אין", "מחשבה", "מטמאתן"]

def words : List String := paragraph7 ++ paragraph8
abbrev intentionRendersSusceptible (householder intends : Bool) : Bool := householder && intends

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["איתיביה", "אביי", "לרב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (h i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 6 = ["עורות", "של", "בעל", "הבית", "מחשבה", "מטמאתן"]) ∧
    (intentionRendersSusceptible h i = true ↔ (h = true ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 5 = ["ושל", "עבדן", "אין", "מחשבה", "מטמאתן"]) ∧
    (intentionRendersSusceptible true true = true ∧ intentionRendersSusceptible false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntentionOverHidesOfHouseholderAndTanner
