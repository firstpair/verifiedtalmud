import VerifiedTalmud.Catalog
/-! 55a:7. In the period before noon, compare a local practice with the practice described for the region. With a common noon cutoff, only a contrary local practice before noon separates the formulations. A local rule reproduces the reported regional pattern for both regions precisely if its customs match that pattern. Agreement on these observations alone therefore leaves open the source of the practice. -/
namespace Talmud.YohananAndTheTwoTestsForWorkOnPassoverEve
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן", "לא", "קשיא", "הא", "ר'", "מאיר", "הא", "ר'", "יהודה", "דתניא", "אמר", "ר'", "יהודה", "ביהודה", "היו", "עושין", "מלאכה", "בערבי", "פסחים", "עד", "חצות", "ובגליל", "אינן", "עושין", "כל", "עיקר", "אמר", "לו", "ר\"מ", "מה", "ראייה", "יהודה", "וגליל", "לכאן", "אלא", "מקום", "שנהגו", "לעשות", "מלאכה", "עושין", "מקום", "שנהגו", "שלא", "לעשות", "אין", "עושין", "מדקאמר", "ר'", "מאיר", "מנהגא", "מכלל", "דרבי", "יהודה", "איסורא", "קאמר"]

def regional (judea beforeNoon : Bool) := judea && beforeNoon
def custom (works beforeNoon : Bool) := works && beforeNoon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["יהודה", "ביהודה"]) else
  false

theorem textualCase (j w b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 13 = ["ביהודה", "היו", "עושין", "מלאכה", "בערבי", "פסחים", "עד", "חצות", "ובגליל", "אינן", "עושין", "כל", "עיקר"] ∧
     (words.drop 37).take 5 = ["מקום", "שנהגו", "לעשות", "מלאכה", "עושין"]) ∧
    (regional j b ≠ custom w b ↔ b = true ∧ j ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases w <;> cases b <;> decide

theorem consequence (j g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 6 = ["מקום", "שנהגו", "שלא", "לעשות", "אין", "עושין"] ∧
     (words.drop 51).take 6 = ["מנהגא", "מכלל", "דרבי", "יהודה", "איסורא", "קאמר"]) ∧
    ((regional true true = custom j true ∧ regional false true = custom g true) ↔ j = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases g <;> decide

end Talmud.YohananAndTheTwoTestsForWorkOnPassoverEve
