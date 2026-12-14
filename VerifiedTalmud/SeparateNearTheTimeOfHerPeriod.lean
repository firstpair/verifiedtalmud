import VerifiedTalmud.Catalog
/-! 18b:7. The flags mark that the expected time of her period is near and that the couple are married. Then they must separate. h counts hours. An onah is half of a twenty-four hour day, either the day or the night. -/
namespace Talmud.SeparateNearTheTimeOfHerPeriod
open Catalog

def words : List String := ["ת\"ר", "(ויקרא", "טו,", "לא)", "והזרתם", "את", "בני", "ישראל", "מטומאתם", "אמר", "רבי", "יאשיה", "מיכן", "אזהרה", "לבני", "ישראל", "שיפרשו", "מנשותיהן", "סמוך", "לוסתן", "וכמה", "אמר", "רבה", "עונה"]

abbrev mustSeparate (nearPeriod married : Bool) : Bool := nearPeriod && married
abbrev onahHours : Nat := 12

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 9).take 4 = ["אמר", "רבי", "יאשיה", "מיכן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 4 = ["וכמה", "אמר", "רבה", "עונה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 4 = ["שיפרשו", "מנשותיהן", "סמוך", "לוסתן"]) ∧
    (mustSeparate true true = true ∧ mustSeparate false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h : Nat) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 20).take 4 = ["וכמה", "אמר", "רבה", "עונה"]) ∧
    (h = 24 / 2 → h = onahHours) := by
  refine ⟨by decide, ?_⟩
  unfold onahHours
  omega

end Talmud.SeparateNearTheTimeOfHerPeriod
