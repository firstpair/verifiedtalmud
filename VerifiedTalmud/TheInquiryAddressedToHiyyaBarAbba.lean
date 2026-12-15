import VerifiedTalmud.Catalog
/-! 37b:9. The questioners are anonymous. Identify Rabbi Ḥiyya bar Abba as the addressee by removing the preposition. Keep the four words of the addressee together. -/
namespace Talmud.TheInquiryAddressedToHiyyaBarAbba
open Catalog

def words : List String := ["בעו", "מיניה", "מרבי", "חייא", "בר", "אבא"]

abbrev address := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 4 = ["מרבי", "חייא", "בר", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 0).take 6 = ["בעו", "מיניה", "מרבי", "חייא", "בר", "אבא"]) ∧
    (words.take 2 = ["בעו","מיניה"] ∧ address.head!.toList.tail = "רבי".toList ∧ address.tail = ["חייא","בר","אבא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 2).take 4 = ["מרבי", "חייא", "בר", "אבא"]) ∧
    (address.drop 4 = [] ∧ address.getLast? = some "אבא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheInquiryAddressedToHiyyaBarAbba
