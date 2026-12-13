import VerifiedTalmud.Catalog
/-! 26b:14. In whole sela units, one ram worth at least two and another worth a positive amount together exceed the two-sela purchase price. Equating price and combined value would rule out this case. Suppose both values are positive whole numbers totaling three. Exactly one animal meets the two-sela threshold, and the other is worth one. This is an illustrative valuation consistent with the reported price. -/
namespace Talmud.TheTwoRamsForTwoSelas
open Catalog

def words : List String := ["מתני׳", "המפריש", "ב'", "סלעים", "לאשם", "ולקח", "בהן", "שני", "אילים", "לאשם", "אם", "היה", "אחד", "מהן", "יפה", "שתי", "סלעים", "יקרב", "לאשמו", "והשני", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה"]

def eligible (value : Nat) := 2 ≤ value

theorem textualCase (x y : Nat) :
    ((words.drop 1).take 4 = ["המפריש", "ב'", "סלעים", "לאשם"] ∧
     (words.drop 5).take 4 = ["ולקח", "בהן", "שני", "אילים"] ∧
     (words.drop 10).take 7 = ["אם", "היה", "אחד", "מהן", "יפה", "שתי", "סלעים"]) ∧
    (eligible x → 0 < y → 2 < x+y) := by
  refine ⟨by decide, ?_⟩
  unfold eligible
  omega

theorem consequence (x y : Nat) :
    ((words.drop 10).take 9 = ["אם", "היה", "אחד", "מהן", "יפה", "שתי", "סלעים", "יקרב", "לאשמו"] ∧
     (words.drop 19).take 2 = ["והשני", "ירעה"]) ∧
    (0 < x → 0 < y → x+y = 3 → ((eligible x ∧ y = 1 ∧ ¬ eligible y) ∨ (eligible y ∧ x = 1 ∧ ¬ eligible x))) := by
  refine ⟨by decide, ?_⟩
  unfold eligible
  omega

end Talmud.TheTwoRamsForTwoSelas
