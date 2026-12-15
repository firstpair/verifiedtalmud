import VerifiedTalmud.Catalog
/-! 101b:1. Compare two possible readings of Rabbi Yosei HaGelili. Assume an otherwise applicable prohibition and isolate the proposed inclusive exception. The paragraph poses a question. No answer is attributed to Rabbi Yosei HaGelili here. -/
namespace Talmud.TheQuestionOfInclusiveProhibitions
open Catalog

def words : List String := ["ורבי", "יוסי", "הגלילי", "לית", "ליה", "איסור", "כולל"]

abbrev additional (accepts broader existing : Bool) := !existing || (accepts && broader)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (b e : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 4 = ["לית", "ליה", "איסור", "כולל"]) ∧
    (additional true b e ≠ additional false b e ↔ b = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 7 = ["ורבי", "יוסי", "הגלילי", "לית", "ליה", "איסור", "כולל"]) ∧
    (additional a b false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheQuestionOfInclusiveProhibitions
