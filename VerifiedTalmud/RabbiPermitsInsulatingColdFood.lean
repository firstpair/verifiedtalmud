import VerifiedTalmud.Catalog
/-! 51b:4–5. The first tanna forbids insulating cold food as he forbids hot food; Rabbi (Yehuda HaNasi) permits insulating cold food. The flag marks hot food. One may not crush snow or hail so its water flows, but one may put it into a cup or bowl. The first flag marks crushing, the second putting it in a vessel. -/
namespace Talmud.RabbiPermitsInsulatingColdFood
open Catalog

def paragraph4 : List String := ["וכשם", "שאין", "טומנין", "את", "החמין", "כך", "אין", "טומנין", "את", "הצונן", "רבי", "התיר", "להטמין", "את", "הצונן"]
def paragraph5 : List String := ["ואין", "מרזקין", "לא", "את", "השלג", "ולא", "את", "הברד", "בשבת", "בשביל", "שיזובו", "מימיו", "אבל", "נותן", "הוא", "לתוך", "הכוס", "או", "לתוך", "הקערה", "ואינו", "חושש:"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayInsulate (p : Person) (hot : Bool) : Bool := if p = «rabi» then !hot else false
abbrev snowOk (crush : Bool) (inCup : Bool) : Bool := !crush && inCup

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 2 = ["רבי", "התיר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 5 = ["רבי", "התיר", "להטמין", "את", "הצונן"]) ∧
    (mayInsulate «rabi» h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 10 = ["אבל", "נותן", "הוא", "לתוך", "הכוס", "או", "לתוך", "הקערה", "ואינו", "חושש:"]) ∧
    (snowOk true c = false ∧ snowOk false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RabbiPermitsInsulatingColdFood
