import VerifiedTalmud.Catalog
/-! 66a:2–3. Test the inference about a promise initiated by the buyer in this objection. Reserve of choice defeats a binding condition. Keep the speaker fixed and compare the two formulations in the challenge, before the response. -/
namespace Talmud.DiscretionInTheBuyersOffer
open Catalog

def paragraph2 : List String := ["אלא", "מתניתא", "דקתני", "לכשיהיו", "לך", "מעות", "אחזיר", "לך", "מותר", "דמוכר", "הוא", "דבעי", "לאתנויי", "מוכר", "לא", "אתני", "ולוקח", "קא", "מתני"]
def paragraph3 : List String := ["ואמרינן", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "ואמר", "רבא", "סיפא", "דאמר", "ליה", "מדעתיה", "טעמא", "דא\"ל", "מדעתיה", "הא", "לא", "א\"ל", "מדעתיה", "לא", "אמרינן", "פטומי", "מילי", "בעלמא", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev condition (buyerSpeaks reservesChoice : Bool) := buyerSpeaks && !reservesChoice

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 27).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["לכשיהיו", "לך", "מעות", "אחזיר", "לך"] ∧
     (words.drop 26).take 6 = ["ואמר", "רבא", "סיפא", "דאמר", "ליה", "מדעתיה"]) ∧
    (condition true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 35).take 10 = ["הא", "לא", "א\"ל", "מדעתיה", "לא", "אמרינן", "פטומי", "מילי", "בעלמא", "הוא"]) ∧
    (condition true false = true ∧ condition true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiscretionInTheBuyersOffer
