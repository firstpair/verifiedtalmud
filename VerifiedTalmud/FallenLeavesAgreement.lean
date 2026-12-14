import VerifiedTalmud.Catalog
/-! 49b:21. The flag records that the pieces are known to have fallen from the object. The dispute is confined to the unspecified case. -/
namespace Talmud.FallenLeavesAgreement
open Catalog

def words : List String := ["אמר", "רב", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "בידוע", "שנשרו", "ממנו", "דברי", "הכל", "אסורות", "ואפילו", "למ\"ד", "אין", "עובדין", "לשברים", "ה\"מ", "עבודת", "כוכבים", "דלאו", "היינו", "אורחיה", "אבל", "הכא", "דמעיקרא", "תבורי", "מיתברי", "היינו", "אורחיה", "כי", "פליגי", "בסתמא"]

abbrev disputed (known : Bool) := !known

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 2).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["בידוע", "שנשרו", "ממנו", "דברי", "הכל", "אסורות"]) ∧
    (disputed k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 3 = ["כי", "פליגי", "בסתמא"]) ∧
    (disputed k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FallenLeavesAgreement
