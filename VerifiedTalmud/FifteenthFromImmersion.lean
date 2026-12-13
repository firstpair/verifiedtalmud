import VerifiedTalmud.Catalog
/-! 39a:14–15. Count only the two reference points under discussion. -/
namespace Talmud.FifteenthFromImmersion
open Catalog

def words : List String := ["ט\"ו", "לטבילתה", "שהן", "כ\"ב", "לראיתה", "דהתם", "בימי", "נדתה", "קאי", "לה", "אבל", "ט\"ו", "לראיתה"]

def elapsed (fromDip : Bool) (n : Nat) := n + if fromDip then 7 else 0
def report (a b : Person) (fromDip : Bool) : Option Nat :=
  if (a,b) = («rav-yehudah-b-yechezkel»,«shmuel-(amora)») then some (elapsed fromDip 15) else none
theorem dates : report «rav-yehudah-b-yechezkel» «shmuel-(amora)» true = some 22 ∧ report «rav-yehudah-b-yechezkel» «shmuel-(amora)» false = some 15 ∧
    (words.take 5) = ["ט\"ו","לטבילתה","שהן","כ\"ב","לראיתה"] := by decide
theorem uniqueShift (a b : Nat) : elapsed true a = elapsed false b ↔ b - a = 7 := by
  simp [elapsed]
  omega
theorem window (d : Bool) : report «rav-yehudah-b-yechezkel» «shmuel-(amora)» d = some 22 ↔ d = true := by cases d <;> decide

end Talmud.FifteenthFromImmersion
