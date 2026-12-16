import VerifiedTalmud.Catalog
/-! 56a:1. The preceding page fixes a single lapse of awareness. In half-fig units the threshold is two and the domain determines aggregation. For two contributions of n units, compare their combined quantity with the maximum in either separate domain. -/
namespace Talmud.TwoHalfMeasuresInOneDomain
open Catalog

def words : List String := ["ברשות", "אחת", "חייב", "בשתי", "רשויות", "פטור"]

abbrev together530 (same : Bool) (a b : Nat) := if same then a+b else max a b

theorem textualCase (s : Bool) :
    ((words.drop 0).take 6 = ["ברשות", "אחת", "חייב", "בשתי", "רשויות", "פטור"]) ∧
    (2 ≤ together530 s 1 1 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    ((words.drop 0).take 6 = ["ברשות", "אחת", "חייב", "בשתי", "רשויות", "פטור"]) ∧
    (together530 true n n - together530 false n n = n) := by
  refine ⟨by decide, ?_⟩
  simp [together530]

end Talmud.TwoHalfMeasuresInOneDomain
