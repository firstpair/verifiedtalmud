import VerifiedTalmud.Catalog
/-! 102a:16. Model the two stated grounds for disadvantage with the same consequence. Limit the claim to these two rules, leaving any further grounds open. -/
namespace Talmud.DeviationAndWithdrawalInTheSettledRules
open Catalog

def words : List String := ["ואיבעית", "אימא", "משום", "דקתני", "לה", "גבי", "הלכתא", "פסיקתא", "כל", "המשנה", "ידו", "על", "התחתונה", "וכל", "החוזר", "בו", "ידו", "על", "התחתונה:"]

abbrev lowerHand (changed withdrew : Bool) := changed || withdrew

theorem textualCase (w : Bool) :
    ((words.drop 8).take 5 = ["כל", "המשנה", "ידו", "על", "התחתונה"] ∧
     (words.drop 13).take 6 = ["וכל", "החוזר", "בו", "ידו", "על", "התחתונה:"]) ∧
    (lowerHand true w = true ∧ lowerHand w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c w : Bool) :
    ((words.drop 8).take 11 = ["כל", "המשנה", "ידו", "על", "התחתונה", "וכל", "החוזר", "בו", "ידו", "על", "התחתונה:"]) ∧
    (lowerHand c w = false ↔ c = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.DeviationAndWithdrawalInTheSettledRules
