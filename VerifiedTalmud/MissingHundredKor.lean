import VerifiedTalmud.Catalog
/-! 19a:11. The threshold is inclusive. Loss leaves the quantity undecidable. -/
namespace Talmud.MissingHundredKor
open Catalog

def words : List String := ["דתניא", "הריני", "נזיר", "אם", "יש", "בכרי", "הזה", "מאה", "כור", "והלך", "ומצאו", "שנגנב", "או", "שאבד", "רבי", "יהודה", "מתיר", "ורבי", "שמעון", "אוסר"]

def bound (p : Person) (heap : Option Nat) : Prop :=
  match heap with
  | none => p = «shimon-bar-yochai»
  | some n => 100 ≤ n
theorem split (heap : Option Nat) : (bound «shimon-bar-yochai» heap ∧ ¬ bound «rabbi-yehudah-b-ilai» heap) ↔ heap = none := by
  cases heap with
  | none => simp [bound] <;> decide
  | some n => simp [bound]
theorem crossing (n : Nat) :
    (¬ bound «rabbi-yehudah-b-ilai» (some n) ∧ bound «shimon-bar-yochai» (some (n+1))) ↔ n = 99 := by
  simp [bound]; omega

end Talmud.MissingHundredKor
