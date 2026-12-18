import VerifiedTalmud.Catalog
/-! 86b:34. Use one-based positions for the five couples. Model the two outcomes recalled by the aligned explanation, leaving the definition of general wording to the ensuing dispute. Under separate formulas only the last is covered. Compare the two rules on all natural numbers, including positions outside the document. -/
namespace Talmud.FiveCouplesAndOneSetOfSignatures
open Catalog

def words : List String := ["חמשה", "שכתבו", "כלל", "כו':", "היכי", "דמי", "כלל", "היכי", "דמי", "טופס"]

abbrev valid1322 (general : Bool) (position : Nat) := 1 ≤ position ∧ position ≤ 5 ∧ (general = true ∨ position = 5)

theorem textualCase (i : Nat) :
    ((words.drop 0).take 4 = ["חמשה", "שכתבו", "כלל", "כו':"]) ∧
    (valid1322 true i ↔ 1 ≤ i ∧ i ≤ 5) := by
  refine ⟨by decide, ?_⟩
  simp [valid1322]

theorem consequence (i : Nat) :
    ((words.drop 4).take 6 = ["היכי", "דמי", "כלל", "היכי", "דמי", "טופס"]) ∧
    ((valid1322 true i ∧ ¬ valid1322 false i) ↔ 1 ≤ i ∧ i < 5) := by
  refine ⟨by decide, ?_⟩
  simp [valid1322] <;> omega

end Talmud.FiveCouplesAndOneSetOfSignatures
