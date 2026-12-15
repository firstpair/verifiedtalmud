import VerifiedTalmud.Catalog
/-! 69a:11–12. The drivers and laborers had been purified for the task. The model assumes no further source of impurity beyond the contact raised in the objection. Later contaminating contact would undermine initial purification in either clause. The paragraph ends by asking why this would not also apply to the first. -/
namespace Talmud.DriversAndContactOnTheWay
open Catalog

def paragraph11 : List String := ["מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "אמר", "רב", "יצחק", "רישא", "במטהר", "חמריו", "ופועליו", "לכך"]
def paragraph12 : List String := ["אי", "הכי", "סיפא", "נמי", "אין", "עם", "הארץ", "מקפיד", "על", "מגע", "חבירו", "אי", "הכי", "אפילו", "רישא", "נמי", "נימא", "הכי"]

def words : List String := paragraph11 ++ paragraph12
abbrev remainsPure (purified laterContact : Bool) := purified && !laterContact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 2 = ["רב", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 5 = ["רישא", "במטהר", "חמריו", "ופועליו", "לכך"]) ∧
    (remainsPure true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 18).take 7 = ["אין", "עם", "הארץ", "מקפיד", "על", "מגע", "חבירו"] ∧
     (words.drop 27).take 5 = ["אפילו", "רישא", "נמי", "נימא", "הכי"]) ∧
    (remainsPure true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DriversAndContactOnTheWay
