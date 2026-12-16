import VerifiedTalmud.Catalog
/-! 17a:1. In the second baraita the writer knows the labor but overlooks Shabbat. The count tracks what can combine at the second writing. After one letter the first contribution remains available. At least one more letter completes the threshold. -/
namespace Talmud.AwarenessBetweenTwoSingleLetters
open Catalog

def words : List String := ["והא", "דתניא", "חייב", "בשגגת", "שבת", "וזדון", "מלאכות", "(דשבתות", "כגופין", "דמיין)", "דקסבר", "אין", "ידיעה", "לחצי", "שיעור"]

abbrev combined423 (interrupts : Bool) (first second : Nat) := if interrupts then second else first + second

theorem textualCase (i : Bool) :
    ((words.drop 2).take 5 = ["חייב", "בשגגת", "שבת", "וזדון", "מלאכות"]) ∧
    (2 ≤ combined423 i 1 1 ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Nat) :
    ((words.drop 10).take 5 = ["דקסבר", "אין", "ידיעה", "לחצי", "שיעור"]) ∧
    (2 ≤ combined423 false 1 n ↔ 1 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [combined423] <;> omega

end Talmud.AwarenessBetweenTwoSingleLetters
