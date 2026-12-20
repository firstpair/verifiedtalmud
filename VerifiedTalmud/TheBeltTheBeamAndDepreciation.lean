import VerifiedTalmud.Catalog
/-! 95a:1, 95a:2, 95a:5. Distinguish the belt itself from a claim for its value. Without reconstruction loss the ordinance’s exception for missing property requires the latter reading. Where extraction would destroy the structure, the Sages treat the installed beam as absent for return in kind while preserving the stated payment of its value. Compare returning a deteriorated animal at its current value with liability measured at theft if change normally acquires and the earlier rule penalizes gain. Restrict the comparison to nonincreasing value. -/
namespace Talmud.TheBeltTheBeamAndDepreciation
open Catalog

def paragraph1 : List String := ["כאן", "בגזילה", "קיימת", "כאן", "בשאין", "גזילה", "קיימת", "והא", "אבנט", "דגזילה", "קיימת", "היא", "מאי", "אבנט", "דמי", "אבנט"]
def paragraph2 : List String := ["וכל", "היכא", "דגזילה", "קיימת", "לא", "עבוד", "רבנן", "תקנתא", "והרי", "מריש", "דגזילה", "קיימת", "היא", "ותנן", "על", "המריש", "הגזול", "שבנאו", "בבירה", "שיטול", "דמיו", "מפני", "תקנת", "השבים", "שאני", "התם", "דכיון", "דאיכא", "פסידא", "דבירה", "שויוה", "רבנן", "כדליתא:"]
def paragraph5 : List String := ["למאי", "נפקא", "מינה", "להיכא", "דכחשא", "מכחש"]
def context94bp17 : List String := ["והשתא", "דאמר", "רב", "נחמן", "בשאין", "גזילה", "קיימת", "אפילו", "תימא", "אידי", "ואידי", "לאחר", "תקנה", "ולא", "קשיא"]
def context95ap4 : List String := ["איבעיא", "להו", "מאי", "טעמיה", "דרבי", "מאיר", "משום", "דקסבר", "שינוי", "במקומו", "עומד", "או", "דילמא", "בעלמא", "שינוי", "קונה", "והכא", "קנסא", "הוא", "דקא", "קניס"]
def context95ap6 : List String := ["תא", "שמע", "גזל", "בהמה", "והזקינה", "עבדים", "והזקינו", "משלם", "כשעת", "הגזילה", "רבי", "מאיר", "אומר", "בעבדים", "אומר", "לו", "הרי", "שלך", "לפניך", "ואילו", "בהמה", "כשעת", "הגזילה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph5

def inKind (existsNow buildingLoss : Bool) := existsNow && !buildingLoss
def animal (penaltyReading : Bool) (original current : Nat) :=
  if penaltyReading then original else current

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context94bp17.drop 1).take 3 = ["דאמר", "רב", "נחמן"]) else
  if p = «rabbi-meir» then decide ((context95ap4.drop 3).take 3 = ["טעמיה", "דרבי", "מאיר"]) else
  false

theorem belt (present : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["כאן", "בגזילה", "קיימת", "כאן", "בשאין", "גזילה", "קיימת"] ∧
     (words.drop 12).take 4 = ["מאי", "אבנט", "דמי", "אבנט"]) ∧
    ((inKind present false = false ↔ present = false) ∧ inKind true false = true) := by
  refine ⟨by decide, ?_⟩
  cases present <;> decide

theorem beam (demolition : Bool) :
    ((words.drop 31).take 4 = ["המריש", "הגזול", "שבנאו", "בבירה"] ∧
     (words.drop 42).take 7 = ["דכיון", "דאיכא", "פסידא", "דבירה", "שויוה", "רבנן", "כדליתא:"]) ∧
    (inKind true demolition = inKind false false ↔ demolition = true) := by
  refine ⟨by decide, ?_⟩
  cases demolition <;> decide

theorem decline (now prior : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (context95ap4.drop 11).take 8 = ["או", "דילמא", "בעלמא", "שינוי", "קונה", "והכא", "קנסא", "הוא"] ∧
     (context95ap6.drop 19).take 4 = ["ואילו", "בהמה", "כשעת", "הגזילה"] ∧
     (words.drop 49).take 6 = ["למאי", "נפקא", "מינה", "להיכא", "דכחשא", "מכחש"]) ∧
    (now ≤ prior → (animal false prior now ≠ animal true prior now ↔ now < prior) ∧ animal true prior now - animal false prior now = prior - now) := by
  refine ⟨by decide, ?_⟩
  simp [animal] <;> omega

end Talmud.TheBeltTheBeamAndDepreciation
