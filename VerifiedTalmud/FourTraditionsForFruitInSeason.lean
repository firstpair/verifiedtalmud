import VerifiedTalmud.Catalog
/-! 82a:10. Add the first report to the explicit alternatives. Preserve Rav Kahana in the quotation without choosing a numbered namesake. Measure days relative to a Friday evening origin. The period models the interpretation of the verse only. -/
namespace Talmud.FourTraditionsForFruitInSeason
open Catalog

def words : List String := ["ושיהו", "אוכלין", "שום", "בע\"ש", "משום", "עונה", "דכתיב", "(תהלים", "א,", "ג)", "אשר", "פריו", "יתן", "בעתו", "וא\"ר", "יהודה", "ואיתימא", "רב", "נחמן", "ואיתימא", "רב", "כהנא", "ואיתימא", "ר'", "יוחנן", "זה", "המשמש", "מטתו", "מע\"ש", "לע\"ש"]

abbrev alternatives := words.count "ואיתימא"
abbrev cycle (n : Nat) := 7*n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 1 = ["יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 11 = ["וא\"ר", "יהודה", "ואיתימא", "רב", "נחמן", "ואיתימא", "רב", "כהנא", "ואיתימא", "ר'", "יוחנן"]) ∧
    (1 + alternatives = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 5 = ["זה", "המשמש", "מטתו", "מע\"ש", "לע\"ש"]) ∧
    (cycle (n+1) - cycle n = 7) := by
  refine ⟨by decide, ?_⟩
  unfold cycle; omega

end Talmud.FourTraditionsForFruitInSeason
