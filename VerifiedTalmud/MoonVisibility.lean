import VerifiedTalmud.Catalog
/-! 133b:7. The cited comparison concerning a clearly visible new moon. -/
namespace Talmud.MoonVisibility
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אשי", "הא", "מני", "רבי", "יוסי", "היא", "דתנן", "בין", "שנראה", "בעליל", "ובין", "שלא", "נראה", "בעליל", "מחללין", "עליו", "את", "השבת", "רבי", "יוסי", "אומר", "נראה", "בעליל", "אין", "מחללין", "עליו", "את", "השבת"]

def cross (p q : Person) (clear : Bool) := decide ((p,q) = («rav-ashi»,«rabbi-yose-b-chalafta»)) && !clear
theorem clause : words.drop 27 = (words.drop 17).take 4 ∧ words[26]? = some "אין" ∧
    cross «rav-ashi» «rabbi-yose-b-chalafta» true = false := by decide
theorem dispute (c : Bool) : cross «rav-ashi» «rabbi-yose-b-chalafta» c ≠ true ↔ c = true := by cases c <;> decide

end Talmud.MoonVisibility
