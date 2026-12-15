import VerifiedTalmud.Catalog
/-! 5a:10. The pair records effectiveness and culpability. Under Abaye’s premise hold effectiveness fixed when quality falls short. Read the final correction as imposing culpability for taking the inferior portion. -/
namespace Talmud.AbayeAndInferiorProduce
open Catalog

def words : List String := ["ולאביי", "אי", "לאו", "דאמר", "רחמנא", "ולא", "תשאו", "עליו", "חטא", "ה\"א", "הכי", "אמר", "רחמנא", "עביד", "מצוה", "מן", "המובחר", "ואי", "לא", "עביד", "חוטא", "לא", "מיקרי", "קמ\"ל"]

abbrev outcome (warning superior : Bool) := (true, warning && !superior)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ולאביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["עביד", "מצוה", "מן", "המובחר"] ∧
     (words.drop 17).take 6 = ["ואי", "לא", "עביד", "חוטא", "לא", "מיקרי"]) ∧
    ((outcome false s).1 = true ∧ (outcome false s).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["ולא", "תשאו", "עליו", "חטא"] ∧
     (words.drop 20).take 4 = ["חוטא", "לא", "מיקרי", "קמ\"ל"]) ∧
    (outcome true s ≠ outcome false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AbayeAndInferiorProduce
