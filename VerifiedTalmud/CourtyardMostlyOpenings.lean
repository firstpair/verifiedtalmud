import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:5–6. The flag says most of the courtyard wall is openings. Rav Yehuda taught “need not reduce” and Rav said to teach “must reduce.” A true flag stands for a requirement to reduce. -/
namespace Talmud.CourtyardMostlyOpenings
open Catalog

def paragraph5 : List String := ["מתני", "ליה", "רב", "יהודה", "לחייא", "בר", "רב", "קמיה", "דרב", "אינו", "צריך", "למעט", "א\"ל", "אתנייה", "צריך", "למעט"]
def paragraph6 : List String := ["אמר", "רב", "יוסף", "מדברי", "רבינו", "נלמד", "חצר", "שרובה", "פתחים", "וחלונות", "אינה", "ניתרת", "בצורת", "הפתח"]

def words : List String := paragraph5 ++ paragraph6
abbrev permittedByFrame (mostlyOpenings : Bool) := !mostlyOpenings

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 4).take 3 = ["לחייא", "בר", "רב"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["דרב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 18).take 1 = ["יוסף"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 8 = ["חצר", "שרובה", "פתחים", "וחלונות", "אינה", "ניתרת", "בצורת", "הפתח"]) ∧
    (permittedByFrame m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (taught corrected : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 3 = ["אתנייה", "צריך", "למעט"]) ∧
    (taught = false → corrected = true → taught ≠ corrected) := by
  refine ⟨by decide, ?_⟩
  cases taught <;> cases corrected <;> decide

end Talmud.CourtyardMostlyOpenings
