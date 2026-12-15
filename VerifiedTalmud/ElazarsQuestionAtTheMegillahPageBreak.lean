import VerifiedTalmud.Catalog
/-! 13a:24. Separate the named speaker from the two-word request for interpretation. The question formula exhausts the rest of this paragraph. The quotation from Job begins on 13b. -/
namespace Talmud.ElazarsQuestionAtTheMegillahPageBreak
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "מאי", "דכתיב"]

abbrev speaker := (words.drop 1).take 2
abbrev question := words.drop 3
abbrev afterVerb := words.drop 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבי", "אלעזר", "מאי", "דכתיב"]) ∧
    (speaker = ["רבי","אלעזר"] ∧ question = ["מאי","דכתיב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 2 = ["מאי", "דכתיב"]) ∧
    (question.drop 2 = [] ∧ speaker ++ question = afterVerb) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarsQuestionAtTheMegillahPageBreak
