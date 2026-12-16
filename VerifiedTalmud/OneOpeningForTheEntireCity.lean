import VerifiedTalmud.Catalog
/-! 59b:1. The city at the end of 59a was public from the outset and remains public. The walls or houses leave a single entrance. The predicate tracks applicability of this clause alone. Other histories may have separate grounds for permission. -/
namespace Talmud.OneOpeningForTheEntireCity
open Catalog

def words : List String := ["ואין", "לה", "אלא", "פתח", "אחד", "מערבין", "את", "כולה"]

abbrev applies594 (originalPublic stillPublic : Bool) (entrances : Nat) := originalPublic && stillPublic && decide (entrances = 1)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["ואין", "לה", "אלא", "פתח", "אחד"]) ∧
    (applies594 true true n = true ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [applies594]

theorem consequence (a b : Bool) :
    ((words.drop 5).take 3 = ["מערבין", "את", "כולה"]) ∧
    (applies594 a b 1 = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OneOpeningForTheEntireCity
