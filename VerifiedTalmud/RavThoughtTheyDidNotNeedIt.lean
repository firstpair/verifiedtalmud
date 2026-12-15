import VerifiedTalmud.Catalog
/-! 19a:9. The first flag says the students ask, the second that Rav thinks they need the explanation. Rav told Rav Kahana and Rav Assi he thought they did not need it. Rav Kahana is left unnamed. He explains only when it is asked and he thinks it is needed. -/
namespace Talmud.RavThoughtTheyDidNotNeedIt
open Catalog

def words : List String := ["אמרו", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "מ\"ט", "לא", "מפרשת", "לן", "כהלין", "מילי", "אמר", "להון", "אמינא", "דלמא", "לא", "צריכיתו:"]

abbrev ravExplains (studentsAsk ravThinksNeeded : Bool) : Bool := studentsAsk && ravThinksNeeded

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 4).take 2 = ["ורב", "אסי"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["לרב"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 4 = ["אמינא", "דלמא", "לא", "צריכיתו:"]) ∧
    (ravExplains true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["מ\"ט", "לא", "מפרשת", "לן", "כהלין", "מילי"]) ∧
    (ravExplains a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavThoughtTheyDidNotNeedIt
