import VerifiedTalmud.Catalog
/-! 28a:9–11. Use only the three cases in the aligned baraita. Other metal stands for the admitted case without assuming a ruling about its fragments. Compare extending the starting rule to other metals with extending it to fragments. The repeated word for beaten work supports the former. -/
namespace Talmud.TheMenorahAndTheRepeatedRequirement
open Catalog

def paragraph9 : List String := ["תנו", "רבנן", "מנורה", "היתה", "באה", "מן", "העשת", "ומן", "הזהב", "עשאה", "מן", "הגרוטאות", "פסולה", "משאר", "מיני", "מתכות", "כשרה", "מאי", "שנא", "מן", "הגרוטאות", "פסולה", "דכתיב", "(שמות", "כה,", "לא)", "מקשה", "והויה", "שאר", "מיני", "מתכות", "נמי", "זהב", "והויה"]
def paragraph10 : List String := ["אמר", "קרא", "תיעשה", "לרבות", "שאר", "מיני", "מתכות", "ואימא", "לרבות", "גרוטאות", "לא", "ס\"ד", "דאמקשה", "כתיבה", "הויה"]
def paragraph11 : List String := ["תיעשה", "נמי", "אמקשה", "כתיב", "מקשה", "מקשה", "לעכב"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Material where | goldBlock | goldPieces | otherMetal deriving DecidableEq
abbrev metalReading (m : Material) := decide (m ≠ .goldPieces)
abbrev piecesReading (m : Material) := decide (m ≠ .otherMetal)

theorem textualCase  :
    ((words.drop 9).take 8 = ["עשאה", "מן", "הגרוטאות", "פסולה", "משאר", "מיני", "מתכות", "כשרה"] ∧
     (words.drop 36).take 5 = ["תיעשה", "לרבות", "שאר", "מיני", "מתכות"]) ∧
    (metalReading .goldBlock = true ∧ metalReading .goldPieces = false ∧ metalReading .otherMetal = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Material) :
    ((words.drop 41).take 3 = ["ואימא", "לרבות", "גרוטאות"] ∧
     (words.drop 53).take 3 = ["מקשה", "מקשה", "לעכב"]) ∧
    (metalReading m = piecesReading m ↔ m = .goldBlock) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheMenorahAndTheRepeatedRequirement
