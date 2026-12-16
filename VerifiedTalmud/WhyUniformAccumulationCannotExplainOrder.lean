import VerifiedTalmud.Catalog
/-! 77b:5. Count the four listed statuses in forward and reverse order. An unrestricted rule gives the same count in reverse. If additional prohibitions never attach, even the stated order yields only the initial one. Both uniform rules fail to distinguish the orders. -/
namespace Talmud.WhyUniformAccumulationCannotExplainOrder
open Catalog

def words : List String := ["(ויקרא", "כא,", "יד)", "אלמנה", "וגרושה", "וחללה", "זונה", "האי", "תנא", "מאי", "קסבר", "אי", "קסבר", "איסור", "חל", "על", "איסור", "איפכא", "נמי", "ואי", "קסבר", "אין", "איסור", "חל", "על", "איסור", "אפילו", "כסדר", "הזה", "נמי", "לא"]

abbrev uniform123 (accumulates : Bool) := if accumulates then (4,4) else (1,1)

theorem textualCase  :
    ((words.drop 3).take 4 = ["אלמנה", "וגרושה", "וחללה", "זונה"] ∧
     (words.drop 11).take 8 = ["אי", "קסבר", "איסור", "חל", "על", "איסור", "איפכא", "נמי"]) ∧
    (uniform123 true = (4,4)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 19).take 12 = ["ואי", "קסבר", "אין", "איסור", "חל", "על", "איסור", "אפילו", "כסדר", "הזה", "נמי", "לא"]) ∧
    ((uniform123 a).1 = (uniform123 a).2 ∧ uniform123 false ≠ (4,4)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhyUniformAccumulationCannotExplainOrder
