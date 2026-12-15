import VerifiedTalmud.Catalog
/-! 15a:9–10. The quoted teaching of Kahana allows the loaves to bear the broader name. Keep the unnumbered attribution. Model only the naming response to the objection, without deriving a full rule of ritual invalidation. -/
namespace Talmud.TheOneWayNameOfTheThanksOffering
open Catalog

def paragraph9 : List String := ["גמ׳", "מ\"ט", "אילימא", "משום", "דרב", "כהנא", "דאמר", "רב", "כהנא", "מנין", "ללחמי", "תודה", "שנקראו", "תודה", "שנאמר", "(ויקרא", "ז,", "יב)", "והקריב", "על", "זבח", "התודה", "חלות"]
def paragraph10 : List String := ["אי", "הכי", "איפכא", "נמי", "הא", "לא", "קשיא", "לחם", "איקרי", "תודה", "תודה", "לא", "איקרי", "לחם"]

def words : List String := paragraph9 ++ paragraph10
inductive Item where | loaves | sacrifice deriving DecidableEq
abbrev called (thing label : Item) := thing = label ∨ label = .sacrifice

theorem textualCase  :
    ((words.drop 9).take 5 = ["מנין", "ללחמי", "תודה", "שנקראו", "תודה"] ∧
     (words.drop 30).take 7 = ["לחם", "איקרי", "תודה", "תודה", "לא", "איקרי", "לחם"]) ∧
    (called .loaves .sacrifice ∧ ¬ called .sacrifice .loaves) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Item) :
    ((words.drop 23).take 4 = ["אי", "הכי", "איפכא", "נמי"] ∧
     (words.drop 30).take 7 = ["לחם", "איקרי", "תודה", "תודה", "לא", "איקרי", "לחם"]) ∧
    ((called x y ∧ ¬ called y x) ↔ x = .loaves ∧ y = .sacrifice) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TheOneWayNameOfTheThanksOffering
