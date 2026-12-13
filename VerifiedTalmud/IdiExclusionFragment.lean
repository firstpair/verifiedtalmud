import VerifiedTalmud.Catalog
/-! 44b:25. The question and reply share a verb. The patronymic does not distinguish the two catalog entries for Idi bar Avin. Only the word introducing the person follows the second verb before the folio boundary. The continuation is not supplied here. -/
namespace Talmud.IdiExclusionFragment
open Catalog

def words : List String := ["והשותה", "מים", "לצמאו", "וכו'", "לאפוקי", "מאי", "א\"ר", "אידי", "בר", "אבין", "לאפוקי", "למאן"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


theorem textualCase  :
    ((words.drop 0).take 3 = ["והשותה", "מים", "לצמאו"] ∧
     (words.drop 4).take 2 = ["לאפוקי", "מאי"] ∧
     (words.drop 6).take 4 = ["א\"ר", "אידי", "בר", "אבין"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 2 = 6 ∧ 6 + 4 = hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["אידי", "בר", "אבין"] ∧
     (words.drop 10).take 2 = ["לאפוקי", "למאן"]) ∧
    (hits.getLast?.getD 0 + 2 = words.length ∧ 11 + 1 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdiExclusionFragment
