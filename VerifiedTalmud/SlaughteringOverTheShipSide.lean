import VerifiedTalmud.Catalog
/-! 41b:6–7. The first flag marks that the blood runs down the ship’s side, the second that one slaughters into a pit. He puts his hand outside the ship and lets the blood run down its sides, and does not slaughter into a pit at all. The first flag marks that he slaughters outside the pit and lets the blood run in, the second that it is in the marketplace. In the marketplace he may not do so, because of “nor shall you walk in their statutes”. -/
namespace Talmud.SlaughteringOverTheShipSide
open Catalog

def paragraph6 : List String := ["תניא", "כוותיה", "דרבא", "היה", "מהלך", "בספינה", "ואין", "לו", "מקום", "בספינה", "לשחוט", "מוציא", "ידו", "חוץ", "לספינה", "ושוחט", "ודם", "שותת", "ויורד", "על", "דופני", "הספינה", "ואין", "שוחט", "לגומא", "כל", "עיקר"]
def paragraph7 : List String := ["והרוצה", "לנקר", "חצרו", "כיצד", "הוא", "עושה", "עושה", "מקום", "חוץ", "לגומא", "ושוחט", "ודם", "שותת", "ויורד", "לגומא", "ובשוק", "לא", "יעשה", "כן", "משום", "שנאמר", "(ויקרא", "יח,", "ג)", "ובחוקותיהם", "לא", "תלכו", "ואם", "עשה", "כן", "צריך", "בדיקה", "אחריו:"]

def words : List String := paragraph6 ++ paragraph7
abbrev shipSlaughter (onShipSide intoPit : Bool) : Bool := onShipSide && !intoPit
abbrev courtyardSlaughter (outsidePit inMarket : Bool) : Bool := outsidePit && !inMarket

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["ודם", "שותת", "ויורד", "על", "דופני", "הספינה"]) ∧
    (shipSlaughter s p = true ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 42).take 4 = ["ובשוק", "לא", "יעשה", "כן"]) ∧
    (courtyardSlaughter o true = false ∧ (courtyardSlaughter o false = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SlaughteringOverTheShipSide
