import VerifiedTalmud.Catalog
/-! 97b:3. Treat the five handbreadths as a proposed vertical unit from the base to the ledge. This computes its consequence without adopting the proposal. Use the same unit throughout the proposed interval. Its positive size makes conversion reversible on the resulting multiples. -/
namespace Talmud.TheProposedFiveHandbreadthHeight
open Catalog

def words : List String := ["קא", "סלקא", "דעתך", "מיסוד", "ועד", "סובב", "באמה", "בת", "חמישה", "בגובה", "ומאי", "חיק", "האמה", "ואמה", "רוחב", "הכי", "קא", "אמר", "מחיק", "האמה", "ועד", "רוחב", "באמה", "בת", "חמשה"]

abbrev short108 (cubits : Nat) := 5 * cubits

theorem textualCase (n : Nat) :
    ((words.drop 0).take 10 = ["קא", "סלקא", "דעתך", "מיסוד", "ועד", "סובב", "באמה", "בת", "חמישה", "בגובה"]) ∧
    (short108 (n+1) = short108 n + 5) := by
  refine ⟨by decide, ?_⟩
  unfold short108
  omega

theorem consequence (a b : Nat) :
    ((words.drop 18).take 7 = ["מחיק", "האמה", "ועד", "רוחב", "באמה", "בת", "חמשה"]) ∧
    (short108 a = short108 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold short108
  omega

end Talmud.TheProposedFiveHandbreadthHeight
