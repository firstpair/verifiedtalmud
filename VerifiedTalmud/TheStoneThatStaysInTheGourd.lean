import VerifiedTalmud.Catalog
/-! 125a:16. The operative test is retention of the stone when water is drawn. The Boolean records whether the stone falls during that test. Taken together the positive and negative clauses distinguish every pair of opposite outcomes in this two-case test. -/
namespace Talmud.TheStoneThatStaysInTheGourd
open Catalog

def words : List String := ["מתני׳", "האבן", "שבקירויה", "אם", "ממלאין", "בה", "ואינה", "נופלת", "ממלאין", "בה", "ואם", "לאו", "אין", "ממלאין", "בה"]

abbrev fill877 (falls : Bool) := !falls

theorem textualCase (falls : Bool) :
    ((words.drop 3).take 7 = ["אם", "ממלאין", "בה", "ואינה", "נופלת", "ממלאין", "בה"]) ∧
    (fill877 falls = true ↔ falls = false) := by
  refine ⟨by decide, ?_⟩
  cases falls <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 10).take 5 = ["ואם", "לאו", "אין", "ממלאין", "בה"]) ∧
    (fill877 a = fill877 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheStoneThatStaysInTheGourd
