import VerifiedTalmud.Catalog
/-! 121a:9. The first flag marks the end of the deaths of the wilderness generation, the second the date. The day is festive because the dying ended on it. The paragraph gives a chain of two: Rav Dimi bar Yosef reports Rav Naḥman. -/
namespace Talmud.FifteenthOfAvWhenTheDyingEnded
open Catalog

def words : List String := ["רב", "דימי", "בר", "יוסף", "אמר", "רב", "נחמן", "יום", "שכלו", "בו", "מתי", "מדבר", "דאמר", "מר", "עד", "שלא", "כלו", "מתי", "מדבר"]

abbrev festive (dyingStopped fifteenthOfAv : Bool) : Bool := dyingStopped && fifteenthOfAv
abbrev source (p : Person) : Option Person := if p = «rav-dimi-b-yosef» then some «rav-nachman-b-yaakov» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-b-yosef» then decide ((words.drop 0).take 4 = ["רב", "דימי", "בר", "יוסף"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-dimi-b-yosef» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 5 = ["יום", "שכלו", "בו", "מתי", "מדבר"]) ∧
    (festive true true = true ∧ festive false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-dimi-b-yosef» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["רב", "דימי", "בר", "יוסף", "אמר", "רב", "נחמן"]) ∧
    (source «rav-dimi-b-yosef» = some «rav-nachman-b-yaakov» ∧ source «rav-nachman-b-yaakov» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifteenthOfAvWhenTheDyingEnded
