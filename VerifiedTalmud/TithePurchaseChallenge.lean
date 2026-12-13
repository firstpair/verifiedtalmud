import VerifiedTalmud.Catalog
/-! 49a:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TithePurchaseChallenge
open Catalog

def words : List String := ["והרי", "מעשר", "דהוא", "נפדה", "ואילו", "לקוח", "בכסף", "מעשר", "אינו", "נפדה", "דתנן", "הלקוח", "בכסף", "מעשר", "שנטמא", "יפדה", "ר'", "יהודה", "אומר", "יקבר", "(נטמא", "אין", "לא", "נטמא", "לא)"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehudah-b-ilai» then atWords ["ר'", "יהודה"] else
  []

theorem premise :
    witness «rabbi-yehudah-b-ilai» = [16] ∧
    atWords ["מעשר", "דהוא", "נפדה"] = [1] ∧
    atWords ["לקוח", "בכסף", "מעשר", "אינו", "נפדה"] = [5] := by decide

theorem analysis :
    witness «rabbi-yehudah-b-ilai» = [16] ∧
    atWords ["הלקוח", "בכסף", "מעשר", "שנטמא", "יפדה"] = [11] ∧
    atWords ["יהודה", "אומר", "יקבר"] = [17] := by decide

end Talmud.TithePurchaseChallenge
