import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83a:6–7. Two thousands and two myriads are added. The people number one less than the required total and the child would have completed it. -/
namespace Talmud.PresenceCountLacksOne
open Catalog

def paragraph6 : List String := ["אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "בבל", "כעיר", "הסמוכה", "לספר", "דמי", "תרגמה", "נהרדעא"]
def paragraph7 : List String := ["דריש", "ר'", "דוסתאי", "דמן", "בירי", "(במדבר", "י,", "לו)", "ובנחה", "יאמר", "שובה", "ה'", "רבבות", "אלפי", "ישראל", "ללמדך", "שאין", "שכינה", "שורה", "על", "ישראל", "פחות", "משני", "אלפים", "ושני", "רבבות", "חסר", "אחת", "והיתה", "אשה", "מעוברת", "ביניהם", "וראויה", "להשלים", "ונבח", "בה", "כלב", "והפילה", "נמצא", "זה", "גורם", "לשכינה", "שתסתלק", "מישראל"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 2).take 3 = ["יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 1 = ["נחמן"]) else
  if p = «rabbi-dostai-of-biri» then decide ((words.drop 17).take 3 = ["דוסתאי", "דמן", "בירי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-dostai-of-biri» = true ∧
     (words.drop 31).take 10 = ["שאין", "שכינה", "שורה", "על", "ישראל", "פחות", "משני", "אלפים", "ושני", "רבבות"]) ∧
    (n = 2 * 1000 + 2 * 10000 → n = 22000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-dostai-of-biri» = true ∧
     (words.drop 41).take 8 = ["חסר", "אחת", "והיתה", "אשה", "מעוברת", "ביניהם", "וראויה", "להשלים"]) ∧
    (n + 1 = 22000 → n < 22000 ∧ n = 21999) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PresenceCountLacksOne
