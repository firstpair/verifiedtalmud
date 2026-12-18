import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 31a:1. Readmission after withdrawal in this version of the teaching. -/
namespace Talmud.PublicRetraction
open Catalog

def words : List String := ["תנו", "רבנן", "וכולן", "שחזרו", "בהן", "אין", "מקבלין", "אותן", "עולמית", "דברי", "ר'", "מאיר", "רבי", "יהודה", "אומר", "חזרו", "במטמוניות", "אין", "מקבלין", "אותן", "בפרהסיא", "מקבלין", "אותן"]

def accepted (p : Person) (openly : Bool) := decide (p = «rabbi-yehudah-b-ilai») && openly

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["דברי", "ר'", "מאיר"]) else
  false

theorem line (o : Bool) : accepted «rabbi-meir» o ≠ accepted «rabbi-yehudah-b-ilai» o ↔ o = true := by cases o <;> decide
theorem recover (p : Person) (o : Bool) : (participant «rabbi-meir» = true) ∧
    (accepted p o = true ↔ p = «rabbi-yehudah-b-ilai» ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  simp [accepted]
theorem shared : (words.drop 5).take 3 = (words.drop 17).take 3 ∧
    (words.drop 18).take 2 = words.drop 21 ∧ accepted «rabbi-yehudah-b-ilai» false = accepted «rabbi-meir» false := by decide

end Talmud.PublicRetraction
