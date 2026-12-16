import VerifiedTalmud.Catalog
/-! 49a:4. The question and the proposal both name Rabbi Eliezer and the Rabbis. The proposal begins after the conditional marker. The leaven qualifier is the last word. The fragment offers a candidate and contains no decision about it. -/
namespace Talmud.TheLeavenDisputeAsACandidate
open Catalog

def words : List String := ["הי", "ר\"א", "ורבנן", "אילימא", "ר\"א", "ורבנן", "דשאור"]

abbrev queried107 := (words.drop 1).take 2
abbrev proposed107 := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["הי", "ר\"א", "ורבנן"] ∧
     (words.drop 3).take 4 = ["אילימא", "ר\"א", "ורבנן", "דשאור"]) ∧
    (proposed107.take 2 = queried107 ∧ queried107.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["אילימא", "ר\"א", "ורבנן", "דשאור"]) ∧
    (proposed107.drop queried107.length = [words.getLast!] ∧ proposed107.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLeavenDisputeAsACandidate
