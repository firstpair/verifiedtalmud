import VerifiedTalmud.Catalog
/-! 14a:12–13. The first flag marks her holding the offering throughout the rite, the second that the purpose is to tire her. It is given to her to weary her. The first flag marks an offering that begins in an Egyptian wicker basket, the second one that ends in a service vessel. Hers does both, whereas others are in a service vessel throughout. -/
namespace Talmud.SotaHoldsHerBarleyOffering
open Catalog

def paragraph12 : List String := ["מתני׳", "היה", "מביא", "את", "מנחתה", "בתוך", "כפיפה", "מצרית", "ונותנה", "על", "ידיה", "כדי", "ליגעה"]
def paragraph13 : List String := ["כל", "המנחות", "תחילתן", "וסופן", "בכלי", "שרת", "וזו", "תחלתה", "בכפיפה", "מצרית", "וסופה", "בכלי", "שרת"]

def words : List String := paragraph12 ++ paragraph13
abbrev fatigued (holdsOffering toWearHer : Bool) : Bool := holdsOffering && toWearHer
abbrev differsFromOthers (startsInBasket endsInVessel : Bool) : Bool := startsInBasket && endsInVessel

theorem textualCase (w : Bool) :
    ((words.drop 8).take 5 = ["ונותנה", "על", "ידיה", "כדי", "ליגעה"]) ∧
    (fatigued true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e : Bool) :
    ((words.drop 19).take 7 = ["וזו", "תחלתה", "בכפיפה", "מצרית", "וסופה", "בכלי", "שרת"]) ∧
    (differsFromOthers true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SotaHoldsHerBarleyOffering
