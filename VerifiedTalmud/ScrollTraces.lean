import VerifiedTalmud.Catalog
/-! 19b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ScrollTraces
open Catalog

def words : List String := ["עד", "שלא", "נמחקה", "מגילה", "אלא", "מאי", "משקה", "לה", "אמר", "רב", "אשי", "לא", "נצרכה", "לשרישומו", "ניכר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  []

theorem problem :
    witness «rav-ashi» = [9] ∧
    atWords ["עד", "שלא", "נמחקה", "מגילה"] = [0] ∧
    atWords ["מאי", "משקה", "לה"] = [5] := by decide

theorem remaining :
    witness «rav-ashi» = [9] ∧
    atWords ["אמר", "רב", "אשי"] = [8] ∧
    atWords ["לא", "נצרכה", "לשרישומו", "ניכר"] = [11] := by decide

end Talmud.ScrollTraces
