import VerifiedTalmud.Catalog
/-! 28b:25. Take the final authority of each transmission, keeping the reporters distinct. The two negative answers agree and both differ from the first answer. Within the three attributed positions, a conclusion different from Yohanan’s identifies Rav. Agreement alone leaves two possible authorities. -/
namespace Talmud.RavAndTheTwoNegativeReportsAboutYehuda
open Catalog

def words : List String := ["ר'", "יהודה", "אומר", "כו':", "א\"ר", "תנחום", "א\"ר", "טבלא", "אמר", "ר'", "ברונא", "אמר", "רב", "הלכה", "כרבי", "יהודה", "רבא", "אמר", "ר\"נ", "אין", "הלכה", "כרבי", "יהודה", "וכן", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "אין", "הלכה", "כר'", "יהודה"]

def supports (p : Person) := p == «rav»
def cited (p : Person) := p = «rav» ∨ p = «rav-nachman-b-yaakov» ∨ p = «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 1 = ["ר\"נ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["כרבי", "יהודה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 25).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["אמר", "רב", "הלכה", "כרבי", "יהודה"] ∧
     (words.drop 16).take 7 = ["רבא", "אמר", "ר\"נ", "אין", "הלכה", "כרבי", "יהודה"] ∧
     (words.drop 31).take 5 = ["יוחנן", "אין", "הלכה", "כר'", "יהודה"]) ∧
    (supports «rav-nachman-b-yaakov» = supports «rabbi-yochanan-b-napacha» ∧ supports «rav» ≠ supports «rav-nachman-b-yaakov» ∧ «rav-nachman-b-yaakov» ≠ «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 3 = ["הלכה", "כרבי", "יהודה"] ∧
     (words.drop 23).take 6 = ["וכן", "אמר", "רבה", "בר", "בר", "חנה"] ∧
     (words.drop 32).take 4 = ["אין", "הלכה", "כר'", "יהודה"]) ∧
    (cited p → (supports p ≠ supports «rabbi-yochanan-b-napacha» ↔ p = «rav»)) := by
  refine ⟨by decide, ?_⟩
  unfold cited
  rintro (rfl|rfl|rfl) <;> decide

end Talmud.RavAndTheTwoNegativeReportsAboutYehuda
