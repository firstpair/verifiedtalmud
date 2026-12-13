import VerifiedTalmud.Catalog
/-! 98a:18–19. TEXT Represent the order of events in Rabbi Yose ben Kisma’s reply, without identifying a historical gate or predicting a date. -/
namespace Talmud.GateSequence
open Catalog

def reply : List String := ["א\"ל", "לכשיפול", "השער", "הזה", "ויבנה", "ויפול", "ויבנה", "ויפול", "ואין", "מספיקין", "לבנותו", "עד", "שבן", "דוד", "בא"]

inductive Event where | fall | build deriving DecidableEq
def order (p : Person) : List Event :=
  if p = «rabbi-yose-b-kisma» then [.fall,.build,.fall,.build,.fall] else []

theorem repeated : reply[4]? = reply[6]? ∧ reply[5]? = reply[7]? ∧ reply[4]? ≠ reply[5]? := by decide

theorem deficit : (order «rabbi-yose-b-kisma»).count .fall = 3 ∧ (order «rabbi-yose-b-kisma»).count .build = 2 := by decide

theorem balance (n : Nat) (hn : n ≤ (order «rabbi-yose-b-kisma»).length) :
    (((order «rabbi-yose-b-kisma»).take n).count .fall = ((order «rabbi-yose-b-kisma»).take n).count .build) ↔
    n = 0 ∨ n = 2 ∨ n = 4 := by
  have h : (order «rabbi-yose-b-kisma»).length = 5 := by decide
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end Talmud.GateSequence
