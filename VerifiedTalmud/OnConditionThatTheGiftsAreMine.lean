import VerifiedTalmud.Catalog
/-! 134a:2–3. “Except” is a reservation; “on condition” is not. The first flag is the wording “on condition”; the second the view that “on condition” is a reservation. One holds that “on condition” is a reservation, the other that it is not. The first flag is the wording “on condition”; the second the view that “on condition” is a reservation. -/
namespace Talmud.OnConditionThatTheGiftsAreMine
open Catalog

def paragraph2 : List String := ["על", "מנת", "אחוץ", "קא", "רמית", "חוץ", "שיורא", "על", "מנת", "לאו", "שיורא"]
def paragraph3 : List String := ["ורמינהו", "על", "מנת", "שהמתנות", "שלי", "המתנות", "שלו", "בהא", "פליגי", "מר", "סבר", "על", "מנת", "שיורא", "הוא", "ומר", "סבר", "על", "מנת", "לאו", "שיורא", "הוא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev giftsToPriest (onCondition : Bool) (reservationView : Bool) : Bool := onCondition && reservationView

theorem textualCase (r : Bool) :
    ((words.drop 0).take 11 = ["על", "מנת", "אחוץ", "קא", "רמית", "חוץ", "שיורא", "על", "מנת", "לאו", "שיורא"]) ∧
    (giftsToPriest true false = false ∧ giftsToPriest false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    ((words.drop 20).take 12 = ["מר", "סבר", "על", "מנת", "שיורא", "הוא", "ומר", "סבר", "על", "מנת", "לאו", "שיורא"]) ∧
    (giftsToPriest true true = true ∧ giftsToPriest c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OnConditionThatTheGiftsAreMine
