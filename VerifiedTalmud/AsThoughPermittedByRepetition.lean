import VerifiedTalmud.Catalog
/-! 30b:7. The initial suggestion of actual permission is rejected. The pair tracks actual permission and the person’s perception in that order. The behavior comes to seem permissible to the person. In the habituated case appearance and the underlying rule diverge. -/
namespace Talmud.AsThoughPermittedByRepetition
open Catalog

def words : List String := ["הותרה", "לו", "ס\"ד", "אלא", "אימא", "נעשית", "לו", "כהיתר"]

abbrev statusPair (accustomed : Bool) := (false,accustomed)

theorem textualCase (a : Bool) :
    ((words.drop 0).take 3 = ["הותרה", "לו", "ס\"ד"]) ∧
    ((statusPair a).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 3).take 5 = ["אלא", "אימא", "נעשית", "לו", "כהיתר"]) ∧
    (statusPair true = (false,true) ∧ (statusPair true).1 ≠ (statusPair true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsThoughPermittedByRepetition
