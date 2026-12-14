import VerifiedTalmud.Catalog
/-! 113a:4–6. The first flag marks a general term in a positive command, the second a detail in a prohibition. Rabbi Avin quotes Rabbi Ila’a, who is left unnamed; Rabbi Avin is taken as rabbi-avin-(ravin), and ר"ש as Rabbi Shimon bar Yoḥai. Not rebuilt as a city, but it may be made into gardens and orchards. -/
namespace Talmud.GeneralPositiveDetailNegative
open Catalog

def paragraph4 : List String := ["ר\"ש", "אומר", "אמר", "הקב\"ה", "וכו':", "לימא", "בדר'", "אבין", "א\"ר", "אילעא", "קמיפלגי", "דא\"ר", "אבין", "א\"ר", "אילעא", "כל", "מקום", "שאתה", "מוצא", "כלל", "בעשה", "ופרט", "בלא", "תעשה", "אין", "דנין", "אותו", "בכלל", "ופרט"]
def paragraph5 : List String := ["דמר", "אית", "ליה", "דרבי", "אבין", "ומר", "לית", "ליה", "דרבי", "אבין"]
def paragraph6 : List String := ["לא", "דכ\"ע", "אית", "להו", "דר'", "אבין", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "עוד", "לגמרי", "משמע", "ומר", "סבר", "עוד", "לכמה", "שהיתה", "אינה", "נבנית", "אבל", "נעשית", "היא", "גנות", "ופרדסים:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev appliesKelal (generalPositive detailNegative : Bool) := !(generalPositive && detailNegative)
abbrev mayRestore (asCity asGardens : Bool) := asGardens && !asCity

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ר\"ש", "אומר", "אמר"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 34).take 5 = ["ומר", "לית", "ליה", "דרבי", "אבין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 15).take 14 = ["כל", "מקום", "שאתה", "מוצא", "כלל", "בעשה", "ופרט", "בלא", "תעשה", "אין", "דנין", "אותו", "בכלל", "ופרט"]) ∧
    (appliesKelal true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 58).take 6 = ["אינה", "נבנית", "אבל", "נעשית", "היא", "גנות"]) ∧
    (mayRestore false true = true ∧ mayRestore true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GeneralPositiveDetailNegative
