import VerifiedTalmud.Catalog
/-! 35a:8–10. The flag records whether he knows where he put the deposit. The flag records whether the bailee made the court trouble itself to collect. -/
namespace Talmud.LostJewelsAndThePalace
open Catalog

def paragraph8 : List String := ["ההוא", "גברא", "דאפקיד", "כיפי", "גביה", "חבריה", "אמר", "ליה", "הב", "לי", "כיפי", "אמר", "ליה", "לא", "ידענא", "היכא", "אותבינהו", "אתא", "לקמיה", "דרב", "נחמן", "אמר", "ליה", "כל", "לא", "ידענא", "פשיעותא", "היא", "זיל", "שלים", "לא", "שילם", "אזל", "רב", "נחמן", "אגביה", "לאפדניה", "מיניה", "לסוף", "אישתכח", "כיפי", "ואיקור", "אמר", "רב", "נחמן", "הדרי", "כיפי", "למרייהו", "והדרא", "אפדנא", "למרה"]
def paragraph9 : List String := ["אמר", "רבא", "הוה", "יתיבנא", "קמיה", "דרב", "נחמן", "ופרקין", "המפקיד", "הוה", "ואמרי", "ליה", "שילם", "ולא", "רצה", "לישבע", "ולא", "אהדר", "לי"]
def paragraph10 : List String := ["ושפיר", "עבד", "דלא", "אהדר", "לי", "מאי", "טעמא", "התם", "לא", "אטרחיה", "לבי", "דינא", "הכא", "אטרחיה", "לבי", "דינא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev negligent (knowsWhere : Bool) := !knowsWhere
abbrev seizedReturned (troubledCourt : Bool) := !troubledCourt

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 33).take 2 = ["רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 51).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 7 = ["כל", "לא", "ידענא", "פשיעותא", "היא", "זיל", "שלים"]) ∧
    (negligent k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 77).take 9 = ["התם", "לא", "אטרחיה", "לבי", "דינא", "הכא", "אטרחיה", "לבי", "דינא"]) ∧
    (seizedReturned t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LostJewelsAndThePalace
