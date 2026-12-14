import VerifiedTalmud.Catalog
/-! 15a:12. Let the distance ridden equal the Sabbath limit, as Aḥer says he measured by his horse’s steps. A true flag denotes Aḥer, identified in the catalog with Elisha ben Abuya. -/
namespace Talmud.AherSabbathLimit
open Catalog

def words : List String := ["ת\"ר", "מעשה", "באחר", "שהיה", "רוכב", "על", "הסוס", "בשבת", "והיה", "רבי", "מאיר", "מהלך", "אחריו", "ללמוד", "תורה", "מפיו", "אמר", "לו", "מאיר", "חזור", "לאחריך", "שכבר", "שיערתי", "בעקבי", "סוסי", "עד", "כאן", "תחום", "שבת", "א\"ל", "אף", "אתה", "חזור", "בך", "א\"ל", "ולא", "כבר", "אמרתי", "לך", "כבר", "שמעתי", "מאחורי", "הפרגוד", "שובו", "בנים", "שובבים", "חוץ", "מאחר"]

abbrev invited (aher : Bool) := !aher

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["רבי", "מאיר"]) else
  if p = «elisha-ben-abuya» then decide ((words.drop 2).take 1 = ["באחר"]) else
  false

theorem textualCase (walked limit : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «elisha-ben-abuya» = true ∧
     (words.drop 21).take 8 = ["שכבר", "שיערתי", "בעקבי", "סוסי", "עד", "כאן", "תחום", "שבת"]) ∧
    (walked = limit → limit < walked + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «elisha-ben-abuya» = true ∧
     (words.drop 43).take 5 = ["שובו", "בנים", "שובבים", "חוץ", "מאחר"]) ∧
    (invited a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AherSabbathLimit
