import VerifiedTalmud.Catalog
/-! 43b:18. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RavinPaymentReading
open Catalog

def words : List String := ["כי", "אתא", "רבין", "א\"ר", "יוחנן", "עבד", "מה", "תלמוד", "לומר", "אם", "עבד", "לרבות", "עבד", "שלא", "בכוונה", "כעבד", "בכוונה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «ravin» then atWords ["רבין"] else
  if p = «rabbi-yochanan-b-napacha» then atWords ["א\"ר", "יוחנן"] else
  []

theorem premise :
    witness «ravin» = [2] ∧
    witness «rabbi-yochanan-b-napacha» = [3] ∧
    atWords ["עבד", "מה", "תלמוד", "לומר", "אם", "עבד"] = [5] := by decide

theorem analysis :
    witness «ravin» = [2] ∧
    witness «rabbi-yochanan-b-napacha» = [3] ∧
    atWords ["לרבות", "עבד", "שלא", "בכוונה", "כעבד", "בכוונה"] = [11] := by decide

end Talmud.RavinPaymentReading
