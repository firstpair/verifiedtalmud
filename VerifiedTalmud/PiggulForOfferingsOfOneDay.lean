import VerifiedTalmud.Catalog
/-! 44a:4–6. The flag says the item has permitting factors, for a person or for the altar; the hours are the eating window of a peace offering. Peace offerings are eaten two days and one night (36 hours); “of the flesh” includes those eaten a day and a night (24 hours), so both are covered. -/
namespace Talmud.PiggulForOfferingsOfOneDay
open Catalog

def paragraph4 : List String := ["כל", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח", "חייבין", "עליו", "משום", "פיגול:"]
def paragraph5 : List String := ["תנו", "רבנן", "או", "אינו", "מביא", "אלא", "כיוצא", "בשלמים.", "מה", "שלמים", "מיוחדים", "נאכלין", "לשני", "ימים", "ולילה", "אחד", "אף", "כל", "נאכל", "לשני", "ימים", "ולילה", "אחד"]
def paragraph6 : List String := ["נאכל", "ליום", "ולילה", "מנין", "תלמוד", "לומר", "מבשר", "כל", "ששירין", "נאכלין", "עולה", "שאין", "שיריה", "נאכלין", "מנין", "תלמוד", "לומר", "זבח"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev eatingHours (days nights : Nat) : Nat := 12 * days + 12 * nights
abbrev piggulApplies (hasPermitter : Bool) (hours : Nat) : Bool := hasPermitter && hours > 0

theorem textualCase (a : Bool) :
    ((words.drop 0).take 11 = ["כל", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח", "חייבין", "עליו", "משום"]) ∧
    (piggulApplies a (eatingHours 2 1) = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 35).take 7 = ["נאכל", "ליום", "ולילה", "מנין", "תלמוד", "לומר", "מבשר"]) ∧
    (eatingHours 2 1 = 36 ∧ eatingHours 1 1 = 24 ∧ piggulApplies true (eatingHours 1 1) = piggulApplies true (eatingHours 2 1)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulForOfferingsOfOneDay
