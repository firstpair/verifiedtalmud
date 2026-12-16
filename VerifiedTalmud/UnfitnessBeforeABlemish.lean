import VerifiedTalmud.Catalog
/-! 19b:7. The question treats unfitness for the designated guilt offering as equivalent to a blemish. Under this proposal an unfit animal need not await a physical defect. Compare the question’s proposal with waiting until an actual blemish appears. The disagreement needs both unfitness and the absence of a physical blemish. -/
namespace Talmud.UnfitnessBeforeABlemish
open Catalog

def words : List String := ["גמ׳", "ולמה", "לי", "תסתאב", "תימכר", "כיון", "דלא", "חזיא", "למילתא", "היינו", "מומא"]

abbrev wait307 (blemished unfit : Bool) := !(blemished || unfit)

theorem textualCase (b : Bool) :
    ((words.drop 1).take 4 = ["ולמה", "לי", "תסתאב", "תימכר"] ∧
     (words.drop 5).take 6 = ["כיון", "דלא", "חזיא", "למילתא", "היינו", "מומא"]) ∧
    (wait307 b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b u : Bool) :
    ((words.drop 5).take 6 = ["כיון", "דלא", "חזיא", "למילתא", "היינו", "מומא"]) ∧
    (wait307 b u ≠ (!b) ↔ b = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases u <;> decide

end Talmud.UnfitnessBeforeABlemish
