import VerifiedTalmud.Catalog
/-! 47a:13. The gloss associates baḥala with growth. Indexing the three fig stages from zero, the intermediate stage shows growth without completion. The explanation of tzemel adds fullness. The index is an ordinal in the three-term analogy. -/
namespace Talmud.GrowthAndTheRipeFig
open Catalog

def words : List String := ["ואיבעית", "אימא", "מהכא", "(זכריה", "יא,", "ח)", "ותקצר", "נפשי", "בהם", "וגם", "נפשם", "בחלה", "בי", "צמל", "כמ\"ד", "יצתה", "מלאה"]

abbrev fig762 (stage : Nat) := (decide (1 ≤ stage), decide (2 ≤ stage))

theorem textualCase  :
    ((words.drop 9).take 4 = ["וגם", "נפשם", "בחלה", "בי"]) ∧
    (fig762 1 = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 13).take 4 = ["צמל", "כמ\"ד", "יצתה", "מלאה"]) ∧
    (n ≤ 2 → (fig762 n = (true,true) ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  simp [fig762] <;> omega

end Talmud.GrowthAndTheRipeFig
