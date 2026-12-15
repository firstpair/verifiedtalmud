import VerifiedTalmud.Catalog
/-! 81b:1. Model the rhetorical objection as an upper bound on cumulative capital punishment. Count liabilities before applying the bound. For the double violation the aligned discussion contrasts two inadvertent sin offerings with at most one capital outcome. Assume liability is established. -/
namespace Talmud.TwoLiabilitiesAndTheLimitOnCumulativePunishment
open Catalog

def words : List String := ["אמר", "ליה", "אדא", "ברי", "בתרי", "קטלי", "קטלת", "ליה:"]

abbrev outcomes (intentional : Bool) (liabilities : Nat) := if intentional then min liabilities 1 else liabilities

theorem textualCase (n : Nat) :
    ((words.drop 4).take 4 = ["בתרי", "קטלי", "קטלת", "ליה:"]) ∧
    (outcomes true n ≤ 1) := by
  refine ⟨by decide, ?_⟩
  simp [outcomes] <;> omega

theorem consequence  :
    ((words.drop 2).take 6 = ["אדא", "ברי", "בתרי", "קטלי", "קטלת", "ליה:"]) ∧
    (outcomes false 2 = 2 ∧ outcomes true 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLiabilitiesAndTheLimitOnCumulativePunishment
