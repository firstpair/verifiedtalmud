import VerifiedTalmud.Catalog
/-! 50a:17. The number is how many ate together; three, four and five may not divide for the zimmun. Six divide up to ten; ten may not divide until twenty. -/
namespace Talmud.WhenADiningGroupMayDivide
open Catalog

def words : List String := ["מתני׳", "ג'", "שאכלו", "כאחת", "אינן", "רשאין", "ליחלק", "וכן", "ד'", "וכן", "חמשה", "ו'", "נחלקין", "עד", "עשרה", "ועשרה", "אין", "נחלקין", "עד", "כ'"]

abbrev mayDivide (n : Nat) : Bool := decide (6 ≤ n ∧ n < 10) || decide (20 ≤ n)

theorem textualCase  :
    ((words.drop 2).take 5 = ["שאכלו", "כאחת", "אינן", "רשאין", "ליחלק"]) ∧
    (mayDivide 3 = false ∧ mayDivide 4 = false ∧ mayDivide 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["ועשרה", "אין", "נחלקין", "עד"]) ∧
    (mayDivide 6 = true ∧ mayDivide 10 = false ∧ mayDivide 19 = false ∧ mayDivide 20 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenADiningGroupMayDivide
