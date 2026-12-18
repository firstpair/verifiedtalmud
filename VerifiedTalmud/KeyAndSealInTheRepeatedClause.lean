import VerifiedTalmud.Catalog
import VerifiedTalmud.KeyOrSealInAnotherCourtyard
/-! 61b:1. The whole clause reappears in 61b:6 after the introduction of the first tanna. Check exact word order and length. Use the aligned reading that either a key or a seal suffices. Compare the opening with the version in the later discussion that dispenses with both. -/
namespace Talmud.KeyAndSealInTheRepeatedClause
open Catalog

def words : List String := ["בחצר", "אחרת", "מותר", "והוא", "שמפתח", "וחותם", "בידו"]

abbrev later1409 := Talmud.KeyOrSealInAnotherCourtyard.paragraph6
abbrev clause1409 := Talmud.KeyOrSealInAnotherCourtyard.firstClause

theorem textualCase  :
    ((words.drop 0).take 7 = ["בחצר", "אחרת", "מותר", "והוא", "שמפתח", "וחותם", "בידו"]) ∧
    (words = (later1409.drop 5).take 7 ∧ words.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k s : Bool) :
    ((words.drop 3).take 4 = ["והוא", "שמפתח", "וחותם", "בידו"]) ∧
    (clause1409 false (k || s) ≠ clause1409 true (k || s) ↔ k = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.KeyAndSealInTheRepeatedClause
