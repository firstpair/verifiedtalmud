import VerifiedTalmud.Catalog
/-! 36b:1. The first flag says the students need Rav’s traditions, the second that they need his reasoning. Rav means students such as Rav Kahana and Rav Assi, who needed his traditions but not his reasoning. Rav Kahana is left unnamed until the catalog separates his namesakes; Rav Assi is the Babylonian student of Rav. Only one who needs the traditions without needing the reasoning. -/
namespace Talmud.StudentsWhoNeededRavsTraditionsOnly
open Catalog

def words : List String := ["כי", "קאמר", "רב", "כגון", "רב", "כהנא", "ורב", "אסי", "דלגמריה", "דרב", "הוו", "צריכי", "ולסבריה", "דרב", "לא", "הוו", "צריכי"]

abbrev traditionsOnly (needTraditions needReasoning : Bool) : Bool := needTraditions && !needReasoning

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  if p = «rav-assi» then decide ((words.drop 6).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 8).take 9 = ["דלגמריה", "דרב", "הוו", "צריכי", "ולסבריה", "דרב", "לא", "הוו", "צריכי"]) ∧
    (traditionsOnly true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 3).take 5 = ["כגון", "רב", "כהנא", "ורב", "אסי"]) ∧
    (traditionsOnly a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StudentsWhoNeededRavsTraditionsOnly
