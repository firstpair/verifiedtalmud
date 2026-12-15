import VerifiedTalmud.Catalog
/-! 17a:7. The first branch is affirmative only under the comparison with a beam. The flag represents that stated subjective condition. The closing words give an explicit negative answer. None would mean no answer was supplied. -/
namespace Talmud.TheConditionInAhasReply
open Catalog

def words : List String := ["רב", "אחא", "מרכיב", "לה", "אכתפיה", "ומרקד", "אמרי", "ליה", "רבנן", "אנן", "מהו", "למיעבד", "הכי", "אמר", "להו", "אי", "דמיין", "עלייכו", "ככשורא", "לחיי", "ואי", "לא", "לא"]

abbrev applies (conditionMet : Bool) := if conditionMet then some true else some false

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 0).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 9).take 4 = ["אנן", "מהו", "למיעבד", "הכי"] ∧
     (words.drop 15).take 5 = ["אי", "דמיין", "עלייכו", "ככשורא", "לחיי"]) ∧
    (applies true = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 20).take 3 = ["ואי", "לא", "לא"]) ∧
    (applies b ≠ none ∧ (applies b = some false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheConditionInAhasReply
