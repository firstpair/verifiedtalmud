import VerifiedTalmud.Catalog
/-! 46b:14–15. The first flag marks being told to wash, the second that the meal is over. Rabbi Ḥiyya explains that Rav was being asked to lead the Grace after Meals, not rebuked. The flags mark a road and a bridge. Precedence is not given on either. -/
namespace Talmud.StandAndWashYourHands
open Catalog

def paragraph14 : List String := ["רב", "ורבי", "חייא", "הוו", "יתבי", "בסעודתא", "קמיה", "דרבי", "אמר", "ליה", "רבי", "לרב", "קום", "משי", "ידך", "חזייה", "דקא", "מרתת", "אמר", "ליה", "בר", "פחתי", "עיין", "בברכת", "מזונא", "קאמר", "לך"]
def paragraph15 : List String := ["ת\"ר", "אין", "מכבדין", "לא", "בדרכים", "ולא", "בגשרים"]

def words : List String := paragraph14 ++ paragraph15
abbrev leadsGrace (toldToWash afterMeal : Bool) : Bool := toldToWash && afterMeal
abbrev defer (onRoad onBridge : Bool) : Bool := !onRoad && !onBridge

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "ורבי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 3 = ["ורבי", "חייא", "הוו"]) else
  if p = «rabi» then decide ((words.drop 6).take 3 = ["קמיה", "דרבי", "אמר"]) else
  false

theorem textualCase (w a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 22).take 5 = ["עיין", "בברכת", "מזונא", "קאמר", "לך"]) ∧
    (leadsGrace true true = true ∧ (leadsGrace w a = true → w = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

theorem consequence (r b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 6 = ["אין", "מכבדין", "לא", "בדרכים", "ולא", "בגשרים"]) ∧
    (defer true b = false ∧ defer r true = false ∧ defer false false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.StandAndWashYourHands
