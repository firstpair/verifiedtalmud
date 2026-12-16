import VerifiedTalmud.Catalog
/-! 17a:1. For impurity arising inside the Temple, the offering case requires the stipulated delay on either account. The predicate tests this timing condition alone. The unresolved issue concerns departure before the interval has elapsed. The proof compares the two views without settling the dilemma. -/
namespace Talmud.TheScopeOfTheTarryingRequirement
open Catalog

def words : List String := ["או", "דלמא", "בפנים", "גמירי", "שהייה", "לא", "שנא", "לקרבן", "ולא", "שנא", "למלקות", "תיקו"]

abbrev threshold302 (both lashes stayed : Bool) := stayed || (lashes && !both)

theorem textualCase (b s : Bool) :
    ((words.drop 0).take 11 = ["או", "דלמא", "בפנים", "גמירי", "שהייה", "לא", "שנא", "לקרבן", "ולא", "שנא", "למלקות"]) ∧
    (threshold302 b false s = s) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 5).take 7 = ["לא", "שנא", "לקרבן", "ולא", "שנא", "למלקות", "תיקו"]) ∧
    (threshold302 true true s ≠ threshold302 false true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheScopeOfTheTarryingRequirement
