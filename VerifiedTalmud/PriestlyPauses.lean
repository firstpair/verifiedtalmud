import VerifiedTalmud.Catalog
/-! 39b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PriestlyPauses
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אין", "הכהנים", "רשאים", "לכוף", "קישרי", "אצבעותיהן", "עד", "שיחזרו", "פניהם", "מן", "הצבור", "א\"ר", "זירא", "א\"ר", "חסדא", "אין", "הקורא", "רשאי", "לקרות", "כהנים", "עד", "שיכלה", "אמן", "מפי", "הצבור"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-chisda» then atWords ["חסדא"] else
  if p = «rav-zera» then atWords ["זירא"] else
  []

theorem gesture :
    witness «rav-chisda» = [2, 17] ∧
    atWords ["לכוף", "קישרי", "אצבעותיהן"] = [6] ∧
    atWords ["עד", "שיחזרו", "פניהם", "מן", "הצבור"] = [9] := by decide

theorem response :
    witness «rav-zera» = [15] ∧
    witness «rav-chisda» = [2, 17] ∧
    atWords ["עד"] = [9, 23] ∧
    atWords ["לקרות", "כהנים"] = [21] ∧
    atWords ["עד", "שיכלה", "אמן", "מפי", "הצבור"] = [23] := by decide

end Talmud.PriestlyPauses
