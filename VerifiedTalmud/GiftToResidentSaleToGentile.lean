import VerifiedTalmud.Catalog
/-! 20a:7–8. As written: a gift to the resident alien and a sale to the gentile, and not the reverse; flags: Rabbi Meir’s view, a resident alien as recipient, a gift. Either way is permitted to either; the word “or” only gives the gift to the resident alien precedence over the sale. -/
namespace Talmud.GiftToResidentSaleToGentile
open Catalog

def paragraph7 : List String := ["שפיר", "קאמר", "ר\"מ", "ור'", "יהודה", "אמר", "לך", "אי", "סלקא", "דעתך", "כדקאמר", "ר\"מ", "לכתוב", "רחמנא", "תתננה", "ואכלה", "ומכור", "או", "למה", "לי", "שמע", "מינה", "לדברים", "ככתבן", "הוא", "דאתא"]
def paragraph8 : List String := ["ור\"מ", "ההוא", "לאקדומי", "נתינה", "דגר", "למכירה", "דעובד", "כוכבים", "ור'", "יהודה", "כיון", "דגר", "אתה", "מצווה", "להחיותו", "וכנעני", "אי", "אתה", "מצווה", "להחיותו", "להקדים", "לא", "צריך", "קרא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev permitted (meirView toResident byGift : Bool) : Bool := meirView || (toResident == byGift)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["שפיר", "קאמר", "ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["יהודה", "אמר", "לך"]) else
  false

theorem textualCase (r g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 4 = ["לדברים", "ככתבן", "הוא", "דאתא"]) ∧
    (permitted false r g = (r == g)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

theorem consequence (r g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 6 = ["לאקדומי", "נתינה", "דגר", "למכירה", "דעובד", "כוכבים"]) ∧
    (permitted true r g = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.GiftToResidentSaleToGentile
