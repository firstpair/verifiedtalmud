import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40b:17–19. Use true for heat-ripened dates and false for windfalls. Keep the attribution to Zeira or Ila open. Track the challenge to windfalls only when the statement is taken to include novelot. -/
namespace Talmud.TheUnassignedReadingsOfNovelot
open Catalog

def paragraph17 : List String := ["ועל", "הנובלות:", "מאי", "נובלות", "ר'", "זירא", "ור'", "אילעא", "חד", "אמר", "בושלי", "כמרא", "וחד", "אמר", "תמרי", "דזיקא"]
def paragraph18 : List String := ["תנן", "ר'", "יהודה", "אומר", "כל", "שהוא", "מין", "קללה", "אין", "מברכין", "עליו", "בשלמא", "למ\"ד", "בושלי", "כמרא", "היינו", "דקרי", "ליה", "מין", "קללה", "אלא", "למאן", "דאמר", "תמרי", "דזיקא", "מאי", "מין", "קללה"]
def paragraph19 : List String := ["אשארא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev readings (firstHeat : Bool) := (firstHeat,!firstHeat)
abbrev objection (heat appliesHere : Bool) := appliesHere && !heat

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["ר'", "זירא"]) else
  if p = «rabbi-ilaa» then decide ((words.drop 6).take 2 = ["ור'", "אילעא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 8 = ["חד", "אמר", "בושלי", "כמרא", "וחד", "אמר", "תמרי", "דזיקא"]) ∧
    ((readings a).1 ≠ (readings a).2 ∧ (readings a).1 = (readings (!a)).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 10 = ["ר'", "יהודה", "אומר", "כל", "שהוא", "מין", "קללה", "אין", "מברכין", "עליו"] ∧
     (words.drop 36).take 8 = ["אלא", "למאן", "דאמר", "תמרי", "דזיקא", "מאי", "מין", "קללה"] ∧
     (words.drop 44).take 1 = ["אשארא"]) ∧
    (objection false true = true ∧ objection h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheUnassignedReadingsOfNovelot
