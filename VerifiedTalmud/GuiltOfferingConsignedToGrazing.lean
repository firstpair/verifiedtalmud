import VerifiedTalmud.Catalog
/-! 4a:19–21. The flags mark an offering consigned to grazing and slaughter without specification. The flags mark a handful taken for its sake and an offering that comes to permit the new grain. -/
namespace Talmud.GuiltOfferingConsignedToGrazing
open Catalog

def paragraph19 : List String := ["ואלא", "הוא", "למה", "לי", "לכדרב", "הונא", "אמר", "רב", "אשם", "שניתק", "לרעייה", "ושחטו", "סתם", "כשר", "לשום", "עולה"]
def paragraph20 : List String := ["ניתק", "אין", "לא", "ניתק", "לא", "אמר", "קרא", "הוא", "בהוייתו", "יהא:"]
def paragraph21 : List String := ["אמר", "רב", "מנחת", "העומר", "שקמצה", "שלא", "לשמה", "פסולה", "הואיל", "ובאת", "להתיר", "ולא", "התירה", "וכן", "אתה", "אומר", "באשם", "נזיר"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev fitAsBurnt (consignedToGrazing slaughteredUnspecified : Bool) : Bool := consignedToGrazing && slaughteredUnspecified
abbrev omerValid (forItsSake permitsNewGrain : Bool) : Bool := forItsSake || !permitsNewGrain

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 7).take 1 = ["רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 8 = ["אשם", "שניתק", "לרעייה", "ושחטו", "סתם", "כשר", "לשום", "עולה"]) ∧
    (fitAsBurnt c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 6 = ["מנחת", "העומר", "שקמצה", "שלא", "לשמה", "פסולה"]) ∧
    (omerValid s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GuiltOfferingConsignedToGrazing
