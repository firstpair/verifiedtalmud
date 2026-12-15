import VerifiedTalmud.Catalog
/-! 124a:4–5. The first flag marks Rabbi Yehuda HaNasi’s view, the second property that reached the father’s hand. The Rabbis read “to give him” as a gift, which counts only once it reached the giver’s hand. The flags are as before. Rabbi Yehuda HaNasi compares the firstborn’s portion to an ordinary heir’s, which includes what had not yet reached the father’s hand. -/
namespace Talmud.GrowthAfterTheFathersDeath
open Catalog

def paragraph4 : List String := ["מאי", "טעמייהו", "דרבנן", "אמר", "קרא", "(דברים", "כא,", "יז)", "לתת", "לו", "פי", "שנים", "מתנה", "קרייה", "רחמנא", "מה", "מתנה", "עד", "דמטיא", "לידיה", "אף", "חלק", "בכורה", "עד", "דמטיא", "לידיה"]
def paragraph5 : List String := ["ורבי", "אומר", "אמר", "קרא", "פי", "שנים", "מקיש", "חלק", "בכורה", "לחלק", "פשוט", "מה", "חלק", "פשוט", "אע\"ג", "דלא", "מטא", "לידיה", "אף", "חלק", "בכורה", "אע\"ג", "דלא", "מטא", "לידיה"]

def words : List String := paragraph4 ++ paragraph5
abbrev doubleShareOfGrowth (followsRebbi reachedHisHand : Bool) : Bool := followsRebbi || reachedHisHand

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 26).take 2 = ["ורבי", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 5 = ["מה", "מתנה", "עד", "דמטיא", "לידיה"]) ∧
    (doubleShareOfGrowth false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 37).take 7 = ["מה", "חלק", "פשוט", "אע\"ג", "דלא", "מטא", "לידיה"]) ∧
    (doubleShareOfGrowth true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GrowthAfterTheFathersDeath
