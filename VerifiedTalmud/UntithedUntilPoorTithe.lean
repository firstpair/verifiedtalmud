import VerifiedTalmud.Catalog
/-! 16b:14–15. Each flag records that one of the four portions has been separated. Rabbi Yose’s derivation extends the prohibition to produce lacking only the poor tithe. -/
namespace Talmud.UntithedUntilPoorTithe
open Catalog

def paragraph14 : List String := ["כמאן", "כי", "האי", "תנא", "דתניא", "אמר", "ר'", "יוסי", "יכול", "לא", "יהא", "חייב", "אלא", "על", "הטבל", "שלא", "הורם", "ממנו", "כל", "עיקר", "הורם", "ממנו", "תרומה", "גדולה", "ולא", "הורם", "ממנו", "מעשר", "ראשון", "מעשר", "ראשון", "ולא", "מעשר", "שני", "ואפי'", "מעשר", "עני", "מנין"]
def paragraph15 : List String := ["ת\"ל", "(דברים", "יב,", "יז)", "לא", "תוכל", "לאכול", "בשעריך", "וגו'", "ולהלן", "הוא", "אומר", "(דברים", "כו,", "יב)", "ואכלו", "בשעריך", "ושבעו", "מה", "להלן", "מעשר", "עני", "אף", "כאן", "מעשר", "עני", "ואמר", "רחמנא", "לא", "תוכל"]

def words : List String := paragraph14 ++ paragraph15
abbrev untithed (terumah first second poor : Bool) := !(terumah && first && second && poor)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 9 = ["הורם", "ממנו", "תרומה", "גדולה", "ולא", "הורם", "ממנו", "מעשר", "ראשון"]) ∧
    (untithed true false s p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 56).take 8 = ["מה", "להלן", "מעשר", "עני", "אף", "כאן", "מעשר", "עני"]) ∧
    (untithed true true true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UntithedUntilPoorTithe
