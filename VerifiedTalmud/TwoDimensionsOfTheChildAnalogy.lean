import VerifiedTalmud.Catalog
/-! 87b:3. The argument put to Rava proposes that a context excluding the first husband’s child should also exclude a deceased child. Under the proposed implication the former exclusion forces the latter. This is the question under debate. In the terumah comparison the earlier child counts while a deceased child does not. That combination meets the proposed implication but refutes its converse. -/
namespace Talmud.TwoDimensionsOfTheChildAnalogy
open Catalog

def words : List String := ["אמר", "ליה", "רב", "יהודה", "מדאסקרתא", "לרבא", "לא", "נעשה", "מתים", "כחיים", "לענין", "יבום", "מקל", "וחומר", "ומה", "במקום", "שעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוסלה", "מן", "התרומה", "לא", "עשה", "מתים", "כחיים", "מקום", "שלא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוטרה", "מן", "הייבום", "אינו", "דין", "שלא", "נעשה", "מתים", "כחיים"]

def inference (firstCounts deadCounts : Bool) := firstCounts || !deadCounts

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["לא", "נעשה", "מתים", "כחיים", "לענין", "יבום"] ∧
     (words.drop 30).take 12 = ["מקום", "שלא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוטרה", "מן", "הייבום"]) ∧
    (inference false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 15 = ["במקום", "שעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוסלה", "מן", "התרומה", "לא", "עשה", "מתים", "כחיים"]) ∧
    (inference true false = true ∧ inference false true = false ∧ inference true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoDimensionsOfTheChildAnalogy
