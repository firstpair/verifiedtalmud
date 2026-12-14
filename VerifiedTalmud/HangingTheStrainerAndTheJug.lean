import VerifiedTalmud.Catalog
/-! 137b:18–19. The first flag marks suspending a strainer, the second hanging a jug on a peg. Rav Yosef rules that suspending the strainer makes one liable to a sin-offering for making a tent, whatever else he hangs. Abaye extends the reasoning: if spreading a hanging object is building a tent, then hanging a jug on a peg would also make one liable, which is absurd. The model shows that the extended rule would hold the jug-hanger liable. -/
namespace Talmud.HangingTheStrainerAndTheJug
open Catalog

def paragraph18 : List String := ["וחכ\"א:", "איבעיא", "להו", "תלה", "מאי", "אמר", "רב", "יוסף", "תלה", "חייב", "חטאת"]
def paragraph19 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "תלא", "כוזא", "בסיכתא", "הכי", "נמי", "דמיחייב"]

def words : List String := paragraph18 ++ paragraph19
abbrev buildsTent (strainer jug : Bool) : Bool := strainer || jug

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 11).take 2 = ["א\"ל", "אביי"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 3 = ["תלה", "חייב", "חטאת"]) ∧
    (buildsTent true j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 8 = ["אלא", "מעתה", "תלא", "כוזא", "בסיכתא", "הכי", "נמי", "דמיחייב"]) ∧
    (buildsTent false true = true ∧ buildsTent false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HangingTheStrainerAndTheJug
