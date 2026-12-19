import VerifiedTalmud.Catalog
/-! 67b:4. Read the six verbs in order. Pouring and mixing precede waving and presentation. Only then come removal of the handful and burning. Model permission for the remainder at the end of the listed service with earlier conditions satisfied. Count completed verbs from pouring and stop at the last one. -/
namespace Talmud.TheOrderOfTheOmerService
open Catalog

def words : List String := ["מתני׳", "בא", "לו", "לעשרון", "נתן", "עליו", "שמנו", "ולבונתו", "יצק", "ובלל", "הניף", "והגיש", "קמץ", "והקטיר", "והשאר", "נאכל", "לכהנים"]

def actions := (words.drop 8).take 6
def remainderForPriests (completed : Nat) := actions.length ≤ completed

theorem textualCase  :
    ((words.drop 4).take 4 = ["נתן", "עליו", "שמנו", "ולבונתו"] ∧
     (words.drop 8).take 6 = ["יצק", "ובלל", "הניף", "והגיש", "קמץ", "והקטיר"]) ∧
    (actions = ["יצק","ובלל","הניף","והגיש","קמץ","והקטיר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 12).take 5 = ["קמץ", "והקטיר", "והשאר", "נאכל", "לכהנים"]) ∧
    (n ≤ 6 → (remainderForPriests n ↔ n = 6) ∧ ¬ remainderForPriests 5) := by
  refine ⟨by decide, ?_⟩
  have h : actions.length = 6 := by decide
  unfold remainderForPriests
  omega

end Talmud.TheOrderOfTheOmerService
