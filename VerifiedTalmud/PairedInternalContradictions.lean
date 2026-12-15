import VerifiedTalmud.Catalog
/-! 102b:3. The two prefixes attach to the same party label in the challenge to the Rabbis. The repeated verb introduces a second internal contradiction. The excerpt gives neither resolution. -/
namespace Talmud.PairedInternalContradictions
open Catalog

def words : List String := ["ורמי", "דרבנן", "אדרבנן", "ורמי", "דר\"ש", "אדר\"ש"]

abbrev first := words.take 3
abbrev second := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["דר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["ורמי", "דרבנן", "אדרבנן"]) ∧
    (first = ["ורמי","דרבנן","אדרבנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 3 = ["ורמי", "דר\"ש", "אדר\"ש"]) ∧
    (first.head? = second.head? ∧ second.drop 1 = ["דר\"ש","אדר\"ש"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PairedInternalContradictions
