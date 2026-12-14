import VerifiedTalmud.Catalog
/-! 24b:6–7. The flag records benefit in the usual manner. Rav Shimi bar Ashi gives this as the case excluded, and the parallel report states it directly. Placing fat on a wound is not its usual use. -/
namespace Talmud.UsualMannerOfBenefit
open Catalog

def paragraph6 : List String := ["איכא", "דאמרי", "א\"ר", "אבהו", "אמר", "ר'", "יוחנן", "כל", "איסורין", "שבתורה", "אין", "לוקין", "עליהן", "אלא", "דרך", "הנאתן", "למעוטי", "מאי", "אמר", "רב", "שימי", "בר", "אשי", "למעוטי", "שאם", "הניח", "חלב", "של", "שור", "הנסקל", "על", "גבי", "מכתו", "שהוא", "פטור", "וכל", "שכן", "אוכל", "חלב", "חי", "שהוא", "פטור"]
def paragraph7 : List String := ["אתמר", "נמי", "אמר", "רב", "אחא", "בר", "עויה", "אמר", "רב", "אסי", "א\"ר", "יוחנן", "הניח", "חלב", "של", "שור", "הנסקל", "על", "גבי", "מכתו", "פטור", "לפי", "שכל", "איסורין", "שבתורה", "אין", "לוקין", "עליהם", "אלא", "דרך", "הנאתן"]

def words : List String := paragraph6 ++ paragraph7
abbrev lashed (usualBenefit : Bool) := usualBenefit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rav-shimi-b-ashi» then decide ((words.drop 20).take 3 = ["שימי", "בר", "אשי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 10).take 6 = ["אין", "לוקין", "עליהן", "אלא", "דרך", "הנאתן"]) ∧
    (lashed u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 54).take 9 = ["הניח", "חלב", "של", "שור", "הנסקל", "על", "גבי", "מכתו", "פטור"]) ∧
    (lashed false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UsualMannerOfBenefit
