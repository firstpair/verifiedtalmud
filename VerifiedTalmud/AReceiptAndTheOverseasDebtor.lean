import VerifiedTalmud.Catalog
/-! 22b:10. Model only the obstacle raised by a possible receipt. Without an exception the debtor’s location cannot remove this obstacle. The reply seeks to prevent avoidance by going abroad. Removing this particular obstacle does not itself establish the underlying debt. -/
namespace Talmud.AReceiptAndTheOverseasDebtor
open Catalog

def words : List String := ["ואי", "חיישת", "לשובר", "התם", "נמי", "ניחוש", "א\"ל", "התם", "כדאמרינן", "טעמא", "שלא", "יהא", "כל", "אחד", "נוטל", "מעותיו", "של", "חבירו", "והולך", "ויושב", "לו", "במדינת", "הים"]

abbrev blocked72 (receiptConcern abroad exception : Bool) := receiptConcern && !(abroad && exception)

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["ואי", "חיישת", "לשובר", "התם", "נמי", "ניחוש"]) ∧
    (blocked72 c true false = blocked72 c false false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c a : Bool) :
    ((words.drop 10).take 13 = ["שלא", "יהא", "כל", "אחד", "נוטל", "מעותיו", "של", "חבירו", "והולך", "ויושב", "לו", "במדינת", "הים"]) ∧
    ((blocked72 c a false ≠ blocked72 c a true) ↔ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.AReceiptAndTheOverseasDebtor
