import VerifiedTalmud.Catalog
/-! 135b:1. Under the proposed answer a personal claim for a maneh still obligates the uncertain respondent. No amount is compelled by this third-party assertion alone. The difference equals the whole amount in dispute. -/
namespace Talmud.UncertaintyAndAnotherPersonsClaim
open Catalog

def words : List String := ["לעולם", "אימא", "לך", "חייב", "ושאני", "הכא", "דכמנה", "לאחר", "בידך", "דמי:"]

abbrev owed382 (personal : Bool) (claim : Nat) := if personal then claim else 0

theorem textualCase  :
    ((words.drop 0).take 4 = ["לעולם", "אימא", "לך", "חייב"]) ∧
    (owed382 true 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 4).take 6 = ["ושאני", "הכא", "דכמנה", "לאחר", "בידך", "דמי:"]) ∧
    (owed382 true n - owed382 false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [owed382]

end Talmud.UncertaintyAndAnotherPersonsClaim
