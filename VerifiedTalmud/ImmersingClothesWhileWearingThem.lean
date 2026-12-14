import VerifiedTalmud.Catalog
/-! 18a:9–10. The flags mark that she wears the clothes and that the day is a Festival. Rav Ḥiyya bar Ashi reports Rav’s ruling. Since she may do it only by wearing them, she remembers the prohibition. -/
namespace Talmud.ImmersingClothesWhileWearingThem
open Catalog

def paragraph9 : List String := ["ת\"ש", "דאמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "נדה", "שאין", "לה", "בגדים", "מערמת", "וטובלת", "בבגדיה", "ואם", "איתא", "נגזור", "דלמא", "אתי", "לאטבולי", "בעינייהו"]
def paragraph10 : List String := ["שאני", "התם", "מתוך", "שלא", "הותרה", "לה", "אלא", "על", "ידי", "מלבוש", "זכורה", "היא"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayImmerseClothes (wearing festival : Bool) : Bool := wearing || !festival

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 3).take 1 = ["חייא"]) else
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 3 = ["מערמת", "וטובלת", "בבגדיה"]) ∧
    (mayImmerseClothes w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 10 = ["מתוך", "שלא", "הותרה", "לה", "אלא", "על", "ידי", "מלבוש", "זכורה", "היא"]) ∧
    (mayImmerseClothes true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ImmersingClothesWhileWearingThem
