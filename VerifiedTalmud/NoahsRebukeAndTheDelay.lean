import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 108a:22–23. The first flag is repentance. The second is fixed as fulfilled here. The second flag is the removal of the one whom Noah says he must still take out from among them. The Hebrew does not name him. -/
namespace Talmud.NoahsRebukeAndTheDelay
open Catalog

def paragraph22 : List String := ["דרש", "ר'", "יוסי", "דמן", "קסרי", "מאי", "דכתיב", "(איוב", "כד,", "יח)", "קל", "הוא", "על", "פני", "מים", "תקולל", "חלקתם", "בארץ", "מלמד", "שהיה", "נח", "הצדיק", "מוכיח", "בהם", "ואומר", "להם", "עשו", "תשובה", "ואם", "לאו", "הקב\"ה", "מביא", "עליכם", "את", "המבול", "ומקפה", "נבלתכם", "על", "המים", "כזיקין", "שנאמר", "קל", "הוא", "על", "פני", "מים", "ולא", "עוד", "אלא", "שלוקחין", "מהם", "קללה", "לכל", "באי", "עולם", "שנאמר", "(איוב", "כד,", "יח)", "תקולל", "חלקתם", "בארץ"]
def paragraph23 : List String := ["לא", "יפנה", "דרך", "כרמים", "מלמד", "שהיו", "מפנים", "דרך", "כרמים", "אמר", "לו", "ומי", "מעכב", "אמר", "להם", "פרידה", "אחת", "יש", "לי", "להוציא", "מכם"]

def words : List String := paragraph22 ++ paragraph23
abbrev floodComes (repented lastOneRemoved : Bool) := !repented && lastOneRemoved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-of-caesarea» then decide ((words.drop 2).take 3 = ["יוסי", "דמן", "קסרי"]) else
  if p = «noah» then decide ((words.drop 20).take 1 = ["נח"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph22.drop 7).take 4 = ["(איוב", "כד,", "יח)", "קל"]) else
  false

theorem textualCase (r : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yose-of-caesarea» = true ∧
     inPassage «noah» = true ∧
     (words.drop 26).take 4 = ["עשו", "תשובה", "ואם", "לאו"]) ∧
    (floodComes r true = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yose-of-caesarea» = true ∧
     inPassage «noah» = true ∧
     (words.drop 77).take 6 = ["פרידה", "אחת", "יש", "לי", "להוציא", "מכם"]) ∧
    (floodComes false d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NoahsRebukeAndTheDelay
