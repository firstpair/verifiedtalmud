import VerifiedTalmud.Catalog
/-! 57a:12–13. The first flag marks that water passes through them. The second places the string on the head, where Rav Huna says all these cases were taught. Strings tied on the neck. When water is kept out, the string interposes only on the head. -/
namespace Talmud.StringsOnTheGirlsHeads
open Catalog

def paragraph12 : List String := ["תנן", "התם", "ואלו", "חוצצין", "באדם", "חוטי", "צמר", "וחוטי", "פשתן", "והרצועות", "שבראשי", "הבנות", "ר'", "יהודה", "אומר", "של", "צמר", "ושל", "שער", "אין", "חוצצין", "מפני", "שהמים", "באין", "בהן", "אמר", "רב", "הונא", "וכולן", "בראשי", "הבנות", "שנינו"]
def paragraph13 : List String := ["מתקיף", "לה", "רב", "יוסף", "למעוטי", "מאי", "אילימא", "למעוטי", "דצואר", "ודמאי", "אילימא", "למעוטי", "דצמר", "השתא", "רך", "על", "גבי", "קשה", "חוצץ", "רך", "על", "גבי", "רך", "מיבעיא"]

def words : List String := paragraph12 ++ paragraph13
abbrev interposes (waterEnters onHead : Bool) := !waterEnters && onHead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 4 = ["יהודה", "אומר", "של", "צמר"]) else
  if p = «rav-huna» then decide ((words.drop 25).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 4 = ["מתקיף", "לה", "רב", "יוסף"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 19).take 6 = ["אין", "חוצצין", "מפני", "שהמים", "באין", "בהן"]) ∧
    (interposes w true = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 36).take 5 = ["למעוטי", "מאי", "אילימא", "למעוטי", "דצואר"]) ∧
    (interposes false h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.StringsOnTheGirlsHeads
