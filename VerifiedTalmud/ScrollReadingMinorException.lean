import VerifiedTalmud.Catalog
/-! 15a:24. Group the first two exclusions together. Vary only the minor clause, without extending it to either other exclusion. Hold the other exclusions fixed. -/
namespace Talmud.ScrollReadingMinorException
open Catalog

def words : List String := ["תנן", "התם", "הכל", "כשרים", "לקרות", "את", "המגילה", "חוץ", "מחרש", "שוטה", "וקטן", "ורבי", "יהודה", "מכשיר", "בקטן"]

abbrev excluded (other minor allowMinor : Bool) := other || (minor && !allowMinor)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["חוץ", "מחרש", "שוטה", "וקטן"] ∧
     (words.drop 11).take 4 = ["ורבי", "יהודה", "מכשיר", "בקטן"]) ∧
    (excluded a m false ≠ excluded a m true ↔ a = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (a m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["ורבי", "יהודה", "מכשיר", "בקטן"]) ∧
    (excluded a m true = excluded a (!m) true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.ScrollReadingMinorException
