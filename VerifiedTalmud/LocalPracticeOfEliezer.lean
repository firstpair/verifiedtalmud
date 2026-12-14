import VerifiedTalmud.Catalog
/-! 14a:8–9. Count wood, charcoal and iron as three stages, of which the last is the product. The flag records that the labor could have been done before the Sabbath. -/
namespace Talmud.LocalPracticeOfEliezer
open Catalog

def paragraph8 : List String := ["תא", "שמע", "במקומו", "של", "רבי", "אליעזר", "היו", "כורתים", "עצים", "לעשות", "פחמים", "בשבת", "לעשות", "ברזל", "במקומו", "של", "ר'", "יוסי", "הגלילי", "היו", "אוכלים", "בשר", "עוף", "בחלב"]
def paragraph9 : List String := ["במקומו", "של", "רבי", "אליעזר", "אין", "במקומו", "של", "רבי", "עקיבא", "לא", "דתניא", "כלל", "אמר", "רבי", "עקיבא", "כל", "מלאכה", "שאפשר", "לעשותה", "מע\"ש", "אין", "דוחה", "את", "השבת"]

def words : List String := paragraph8 ++ paragraph9
abbrev overrides (possibleBefore : Bool) := !possibleBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 4 = ["במקומו", "של", "רבי", "אליעזר"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 17).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 36).take 3 = ["אמר", "רבי", "עקיבא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 8 = ["היו", "כורתים", "עצים", "לעשות", "פחמים", "בשבת", "לעשות", "ברזל"]) ∧
    (k = 3 → k - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 35).take 8 = ["כלל", "אמר", "רבי", "עקיבא", "כל", "מלאכה", "שאפשר", "לעשותה"]) ∧
    (overrides p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LocalPracticeOfEliezer
