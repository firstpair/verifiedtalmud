import VerifiedTalmud.Catalog
/-! 87b:14. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BlankMarginEvidence
open Catalog

def words : List String := ["א\"ר", "אבא", "אמר", "רב", "כשיש", "ריוח", "מלמטה", "ודלמא", "זמן", "דבתרא", "מיגז", "גזייה", "כדא\"ר", "אבא", "א\"ר", "כשיש", "ריוח", "מלמטה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-abba» then atWords ["אבא"] else
  if p = «rav» then atWords ["אמר", "רב"] else
  []

theorem margin :
    witness «rabbi-abba» = [1, 13] ∧
    witness «rav» = [2] ∧
    atWords ["אמר", "רב"] = [2] ∧
    atWords ["כשיש", "ריוח", "מלמטה"] = [4, 15] := by decide

theorem date :
    witness «rabbi-abba» = [1, 13] ∧
    witness «rav» = [2] ∧
    atWords ["ודלמא", "זמן", "דבתרא"] = [7] ∧
    atWords ["מיגז", "גזייה"] = [10] := by decide

end Talmud.BlankMarginEvidence
