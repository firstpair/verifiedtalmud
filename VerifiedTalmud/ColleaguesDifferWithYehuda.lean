import VerifiedTalmud.Catalog
/-! 80b:13. A true flag means his colleagues disagree. Rav Sheizvi reports the inference. The inference is drawn from this clause of the Mishnah. -/
namespace Talmud.ColleaguesDifferWithYehuda
open Catalog

def words : List String := ["ניתוספו", "עליהן", "מוסיף", "ומזכה", "וכו':", "אמר", "רב", "שיזבי", "אמר", "רב", "חסדא", "זאת", "אומרת", "חלוקין", "עליו", "חביריו", "על", "ר'", "יהודה"]

abbrev unanimous (colleaguesDiffer : Bool) := !colleaguesDiffer

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 7).take 1 = ["שיזבי"]) else
  if p = «rav-chisda» then decide ((words.drop 10).take 1 = ["חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["זאת", "אומרת", "חלוקין", "עליו", "חביריו", "על", "ר'", "יהודה"]) ∧
    (unanimous d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["ניתוספו", "עליהן", "מוסיף", "ומזכה"]) ∧
    (unanimous true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ColleaguesDifferWithYehuda
