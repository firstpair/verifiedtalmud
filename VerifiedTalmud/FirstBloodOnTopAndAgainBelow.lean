import VerifiedTalmud.Catalog
/-! 81b:9–10. All agree he places it again below, and both count for him. The first flag is that he placed it above; the second that the blood was a mixture with sin-offering blood. Once the sin-offering blood was placed above, the rest is a remainder, and it goes below where burnt-offering blood goes: the place of the burnt offering is the place of the remainders. The first flag is the burnt offering’s place; the second that the sin-offering blood was already placed above. -/
namespace Talmud.FirstBloodOnTopAndAgainBelow
open Catalog

def paragraph9 : List String := ["ת\"ש", "נתן", "למעלה", "ולא", "נמלך", "אלו", "ואלו", "מודים", "שיחזור", "ויתן", "למטה", "אלו", "ואלו", "עולין", "לו"]
def paragraph10 : List String := ["מאי", "לאו", "דאיערוב", "חטאת", "ועולה", "וכיון", "דיהיב", "ליה", "למעלה", "הוו", "להו", "שירים", "וקתני", "אלו", "ואלו", "מודים", "שיחזור", "ויתן", "למטה", "ושמע", "מינה", "מקום", "עולה", "מקום", "שירים"]

def words : List String := paragraph9 ++ paragraph10
abbrev placeBelowAgain (placedAbove mixedWithSinOffering : Bool) : Bool := placedAbove && mixedWithSinOffering
abbrev remainderPlace (burntOfferingPlace : Bool) (afterSinOfferingAbove : Bool) : Bool := burntOfferingPlace && afterSinOfferingAbove

theorem textualCase (m : Bool) :
    ((words.drop 1).take 10 = ["נתן", "למעלה", "ולא", "נמלך", "אלו", "ואלו", "מודים", "שיחזור", "ויתן", "למטה"]) ∧
    (placeBelowAgain true true = true ∧ placeBelowAgain false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    ((words.drop 34).take 6 = ["ושמע", "מינה", "מקום", "עולה", "מקום", "שירים"]) ∧
    (remainderPlace true true = true ∧ remainderPlace b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstBloodOnTopAndAgainBelow
