import VerifiedTalmud.Catalog
/-! 7a:1. The question distinguishes fixed from sliding-scale offerings for the proposed teruma case. Hearing testimony and an uttered oath motivate the possibility of a different rule. For this illustration the fixed route is unavailable. Once the textual exclusion also closes the sliding-scale route, no analogy from the two examples changes the outcome. -/
namespace Talmud.VaryingOfferingForTeruma
open Catalog

def words : List String := ["עולה", "ויורד", "ניתי", "מידי", "דהוה", "אשמיעת", "קול", "ואביטוי", "שפתים"]

def context6bp17 : List String := ["ואימא", "תרומה", "שהזהיר", "וענש", "לא", "אשכחן", "עון", "מיתה", "דחייב", "עליה", "קרבן"]
def context6bp18 : List String := ["אימא", "ה\"מ", "קרבן", "קבוע", "אבל"]
def context7ap2 : List String := ["אמר", "קרא", "(ויקרא", "ה,", "ג)", "בה", "בה", "למעוטי", "תרומה"]
def candidate (fixedAllowed variableAllowed : Bool) := fixedAllowed || variableAllowed

theorem textualCase  :
    ((words.drop 0).take 3 = ["עולה", "ויורד", "ניתי"]) ∧
    (((context6bp17.drop 0).take 2 = ["ואימא", "תרומה"] ∧ (context6bp18.drop 2).take 3 = ["קרבן", "קבוע", "אבל"]) ∧ (candidate false true = true ∧ candidate false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (analogy : Bool) :
    ((words.drop 5).take 4 = ["אשמיעת", "קול", "ואביטוי", "שפתים"]) ∧
    (((context6bp17.drop 0).take 2 = ["ואימא", "תרומה"] ∧ (context6bp18.drop 2).take 3 = ["קרבן", "קבוע", "אבל"] ∧ (context7ap2.drop 6).take 3 = ["בה", "למעוטי", "תרומה"]) ∧ (candidate false (analogy && false) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases analogy <;> decide

end Talmud.VaryingOfferingForTeruma
