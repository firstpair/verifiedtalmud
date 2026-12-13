import VerifiedTalmud.Catalog
/-! 65b:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.WomanSpeaksToSaul
open Catalog

def words : List String := ["תא", "שמע", "(שמואל", "א", "כח,", "יג)", "ותאמר", "האשה", "אל", "שאול", "אלהים", "ראיתי", "עולים", "מן", "הארץ", "מאי", "לאו", "דמשתעי", "כי", "אורחיה", "לא", "דיתיב", "בין", "הפרקים", "ומשתעי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «king-saul» then atWords ["שאול"] else
  []

theorem premise :
    witness «king-saul» = [9] ∧
    atWords ["ותאמר", "האשה", "אל", "שאול"] = [6] ∧
    atWords ["אלהים", "ראיתי", "עולים", "מן", "הארץ"] = [10] := by decide

theorem analysis :
    witness «king-saul» = [9] ∧
    atWords ["מאי", "לאו", "דמשתעי", "כי", "אורחיה"] = [15] ∧
    atWords ["לא", "דיתיב", "בין", "הפרקים", "ומשתעי"] = [20] := by decide

end Talmud.WomanSpeaksToSaul
