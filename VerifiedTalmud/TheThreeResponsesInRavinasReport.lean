import VerifiedTalmud.Catalog
/-! 3a:14. Classify the alternatives in Ravina’s report by whether the place permits recitation. Leave his numbered identity open. The aligned explanation reads the second condition as inability to move four cubits. No claim about efficacy is assumed. -/
namespace Talmud.TheThreeResponsesInRavinasReport
open Catalog

def words : List String := ["אמר", "רבינא", "שמע", "מינה", "האי", "מאן", "דמיבעית", "אע\"ג", "דאיהו", "לא", "חזי", "מזליה", "חזי", "מאי", "תקנתיה", "ליקרי", "ק\"ש", "ואי", "קאים", "במקום", "הטנופת", "לינשוף", "מדוכתיה", "ארבע", "גרמידי", "ואי", "לא", "לימא", "הכי", "עיזא", "דבי", "טבחי", "שמינא", "מינאי:"]

inductive Response where | shema | moveFour | formula deriving DecidableEq
abbrev response (clean canMove : Bool) := if clean then Response.shema else if canMove then .moveFour else .formula

theorem textualCase (c m : Bool) :
    ((words.drop 0).take 2 = ["אמר", "רבינא"] ∧
     (words.drop 13).take 4 = ["מאי", "תקנתיה", "ליקרי", "ק\"ש"]) ∧
    (response c m = .shema ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence (c m : Bool) :
    ((words.drop 17).take 8 = ["ואי", "קאים", "במקום", "הטנופת", "לינשוף", "מדוכתיה", "ארבע", "גרמידי"] ∧
     (words.drop 25).take 4 = ["ואי", "לא", "לימא", "הכי"]) ∧
    (response c m = .formula ↔ c = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.TheThreeResponsesInRavinasReport
