import VerifiedTalmud.Catalog
/-! 43a:1. The preceding challenge on 42b merges two cut cases and disallows one extra perforation. The answer keeps the two previously omitted cases. With the two deductions from 42b fixed, any partial restoration leaves a positive deficit equal to the number still omitted. -/
namespace Talmud.RestoringTheTwoOmittedCases
open Catalog

def words : List String := ["אלא", "הנך", "תרתי", "דאפקת", "לא", "תיפוק"]

abbrev total161 (restored : Nat) := (18 - 1 - 1 : Nat) + restored

theorem textualCase (n : Nat) :
    ((words.drop 0).take 6 = ["אלא", "הנך", "תרתי", "דאפקת", "לא", "תיפוק"]) ∧
    (total161 n = 18 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold total161
  omega

theorem consequence (n : Nat) :
    ((words.drop 2).take 4 = ["תרתי", "דאפקת", "לא", "תיפוק"]) ∧
    (n < 2 → total161 n < 18 ∧ 18 - total161 n = 2 - n) := by
  refine ⟨by decide, ?_⟩
  unfold total161
  omega

end Talmud.RestoringTheTwoOmittedCases
