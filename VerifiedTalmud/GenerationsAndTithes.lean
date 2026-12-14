import VerifiedTalmud.Catalog
/-! 81a:13. A true flag denotes bringing produce in through the main entrance. Roofs and enclosures are grouped as the other route. -/
namespace Talmud.GenerationsAndTithes
open Catalog

def words : List String := ["ואמר", "רבב\"ח", "א\"ר", "יוחנן", "משום", "ר'", "יהודה", "בר", "אילעי", "בא", "וראה", "שלא", "כדורות", "הראשונים", "דורות", "האחרונים", "דורות", "הראשונים", "מכניסין", "פירותיהן", "דרך", "טרקסמון", "כדי", "לחייבן", "במעשר", "דורות", "האחרונים", "מכניסין", "פירותיהן", "דרך", "גגות", "ודרך", "קרפיפות", "כדי", "לפוטרן", "מן", "המעשר"]

abbrev tithed (viaGate : Bool) := viaGate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["יהודה", "בר", "אילעי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 9 = ["דורות", "הראשונים", "מכניסין", "פירותיהן", "דרך", "טרקסמון", "כדי", "לחייבן", "במעשר"]) ∧
    (tithed v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 8 = ["דרך", "גגות", "ודרך", "קרפיפות", "כדי", "לפוטרן", "מן", "המעשר"]) ∧
    (tithed a ≠ tithed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GenerationsAndTithes
