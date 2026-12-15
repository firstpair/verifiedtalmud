import VerifiedTalmud.Catalog
/-! 50b:8. One unit means half of a tenth of an ephah. Compare the newly prepared amount with the amount offered after loss or impurity. The replacement is drawn from a complete tenth. Exactly half is offered. -/
namespace Talmud.ReplacingTheAfternoonHalfFromAWhole
open Catalog

def words : List String := ["נטמא", "מחצה", "של", "בין", "הערבים", "או", "שאבד", "יכול", "יביא", "חצי", "עשרון", "מביתו", "ערבית", "ויקריב", "ת\"ל", "מחציתה", "בבקר", "ומחציתה", "בערב", "מחצה", "משלם", "הוא", "מביא"]

abbrev validReplacement (prepared offered : Nat) := prepared = 2 ∧ 2 * offered = prepared

theorem textualCase (n : Nat) :
    ((words.drop 0).take 7 = ["נטמא", "מחצה", "של", "בין", "הערבים", "או", "שאבד"] ∧
     (words.drop 7).take 5 = ["יכול", "יביא", "חצי", "עשרון", "מביתו"]) ∧
    (¬ validReplacement 1 n) := by
  refine ⟨by decide, ?_⟩
  unfold validReplacement; omega

theorem consequence (p o : Nat) :
    ((words.drop 19).take 4 = ["מחצה", "משלם", "הוא", "מביא"]) ∧
    (validReplacement p o ↔ p = 2 ∧ o = 1) := by
  refine ⟨by decide, ?_⟩
  unfold validReplacement; omega

end Talmud.ReplacingTheAfternoonHalfFromAWhole
