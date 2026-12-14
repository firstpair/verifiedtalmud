import VerifiedTalmud.Catalog
/-! 145a:13–14. Kind 1 is the bridal gifts and kind 2 the betrothal money. Whether he or she died, or he retracted, only the gifts return; if she retracted, the betrothal money returns as well. Someone may hear that the money was returned without hearing of her bill of divorce. -/
namespace Talmud.BetrothalMoneyReturned
open Catalog

def paragraph13 : List String := ["אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "בכל", "מקום", "שנהגו", "להחזיר", "מחזירין", "ותרגומא", "נהרדעא", "שאר", "בבל", "מאי", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "מוהרי", "הדרי", "קדושי", "לא", "הדרי", "אמר", "רב", "פפא", "הלכתא", "בין", "שמת", "הוא", "בין", "שמתה", "היא", "והדר", "ביה", "הוא", "מוהרי", "הדרי", "קדושי", "לא", "הדרי", "הדרא", "בה", "איהי", "אפי'", "קדושי", "נמי", "הדרי"]
def paragraph14 : List String := ["אמימר", "אמר", "קדושי", "לא", "הדרי", "גזירה", "שמא", "יאמרו", "קדושין", "תופסין", "באחותה", "רב", "אשי", "אמר", "גיטה", "מוכיח", "עליה", "והא", "דרב", "אשי", "בדותא", "היא", "דאיכא", "דשמע", "בהא", "ולא", "שמע", "בהא:"]

def words : List String := paragraph13 ++ paragraph14
abbrev returned (kind : Nat) (sheRetracted : Bool) := kind == 1 || sheRetracted
abbrev mistaken (heardReturn heardBill : Bool) := heardReturn && !heardBill

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 2).take 3 = ["יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 18).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 2 = ["ורב", "יוסף"]) else
  if p = «rav-pappa» then decide ((words.drop 29).take 2 = ["רב", "פפא"]) else
  if p = «amemar» then decide ((words.drop 53).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 64).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 5 = ["מוהרי", "הדרי", "קדושי", "לא", "הדרי"] ∧
     (words.drop 46).take 3 = ["הדרא", "בה", "איהי"]) ∧
    (returned 1 r = true ∧ (returned 2 r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h g : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 58).take 6 = ["גזירה", "שמא", "יאמרו", "קדושין", "תופסין", "באחותה"] ∧
     (words.drop 75).take 5 = ["דאיכא", "דשמע", "בהא", "ולא", "שמע"]) ∧
    (mistaken h g = true ↔ (h = true ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases g <;> decide

end Talmud.BetrothalMoneyReturned
