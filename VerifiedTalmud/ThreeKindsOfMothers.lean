import VerifiedTalmud.Catalog
/-! 7b:7. Some bring an offering that is eaten, some bring one that is not eaten; the flags mark bringing and eating, the codes 2 and 1. Those who bring nothing; three distinct statuses result. -/
namespace Talmud.ThreeKindsOfMothers
open Catalog

def words : List String := ["מתני׳", "יש", "מביאות", "קרבן", "ונאכל", "ויש", "מביאות", "קרבן", "ואינו", "נאכל", "ויש", "שאינם", "מביאות"]

abbrev status (brings eaten : Bool) : Nat := if !brings then 0 else if eaten then 2 else 1

theorem textualCase  :
    ((words.drop 1).take 4 = ["יש", "מביאות", "קרבן", "ונאכל"]) ∧
    (status true true = 2 ∧ status true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["ויש", "שאינם", "מביאות"]) ∧
    (status false true = 0 ∧ status false false = 0 ∧ [status true true, status true false, status false false].eraseDups.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeKindsOfMothers
