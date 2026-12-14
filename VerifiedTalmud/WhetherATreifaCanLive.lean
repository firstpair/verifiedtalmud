import VerifiedTalmud.Catalog
/-! 11b:6. Whether a treifa can live: Rav Ḥisda holds it cannot, Rava that it can. The flags mark each one’s view that it lives. No; they differ only because Rava holds it lives and Rav Ḥisda does not. -/
namespace Talmud.WhetherATreifaCanLive
open Catalog

def words : List String := ["מאי", "איכא", "בין", "רב", "חסדא", "לרבא", "איכא", "בינייהו", "טרפה", "חיה", "רב", "חסדא", "סבר", "לה", "כמאן", "דאמר", "טרפה", "אינה", "חיה", "ורבא", "סבר", "לה", "כמ\"ד", "טרפה", "חיה"]

abbrev differ (hisdaLives ravaLives : Bool) := hisdaLives != ravaLives

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 3 = ["רב", "חסדא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["ורבא", "סבר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 9 = ["רב", "חסדא", "סבר", "לה", "כמאן", "דאמר", "טרפה", "אינה", "חיה"]) ∧
    (differ false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["ורבא", "סבר", "לה", "כמ\"ד", "טרפה", "חיה"]) ∧
    (differ h h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhetherATreifaCanLive
