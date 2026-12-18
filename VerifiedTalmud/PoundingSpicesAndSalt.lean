import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14a:7–8. The flag says the salt is pounded together with spices. Salt pounded by itself is the false flag. -/
namespace Talmud.PoundingSpicesAndSalt
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כל", "הנדוכין", "נדוכין", "כדרכן", "ואפילו", "מלח", "והא", "אמרת", "מלח", "בעיא", "שנוי", "הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "אמר", "רבי", "מאיר", "לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "הנדוכין", "שנדוכין", "כדרכן", "ומלח", "עמהן"]
def paragraph8 : List String := ["לא", "נחלקו", "אלא", "לדוכה", "בפני", "עצמה", "שבית", "שמאי", "אומרים", "מלח", "בפך", "ובעץ", "הפרור", "לצלי", "אבל", "לא", "לקדרה", "ובית", "הלל", "אומרים", "בכל", "דבר", "בכל", "דבר", "סלקא", "דעתך", "אלא", "אימא", "לכל", "דבר"]

def words : List String := paragraph7 ++ paragraph8
abbrev normalWay (withSpices : Bool) := withSpices

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-meir» then decide ((words.drop 24).take 1 = ["מאיר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shammai» then decide ((paragraph7.drop 27).take 2 = ["בית", "שמאי"]) else
  if p = «hillel» then decide ((paragraph7.drop 29).take 2 = ["ובית", "הלל"]) else
  false

theorem textualCase (s : Bool) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 12 = ["לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "הנדוכין", "שנדוכין", "כדרכן", "ומלח", "עמהן"]) ∧
    (normalWay s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 37).take 6 = ["לא", "נחלקו", "אלא", "לדוכה", "בפני", "עצמה"]) ∧
    (normalWay false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PoundingSpicesAndSalt
