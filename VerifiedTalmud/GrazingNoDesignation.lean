import VerifiedTalmud.Catalog
/-! 73a:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GrazingNoDesignation
open Catalog

def words : List String := ["שחטו", "ונודע", "וכו':", "א\"ר", "הונא", "אמר", "רב", "אשם", "שניתק", "לרעיה", "ושחטו", "סתם", "כשר", "לעולה", "אלמא", "קסבר", "לא", "בעי", "עקירה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["א\"ר", "הונא"] else
  if p = «rav» then atWords ["אמר", "רב", "אשם"] else
  []

theorem premise :
    witness «rav-huna» = [3] ∧
    witness «rav» = [5] ∧
    atWords ["אשם", "שניתק", "לרעיה", "ושחטו", "סתם", "כשר", "לעולה"] = [7] := by decide

theorem analysis :
    witness «rav-huna» = [3] ∧
    witness «rav» = [5] ∧
    atWords ["ושחטו", "סתם"] = [10] ∧
    atWords ["אלמא", "קסבר", "לא", "בעי", "עקירה"] = [14] := by decide

end Talmud.GrazingNoDesignation
