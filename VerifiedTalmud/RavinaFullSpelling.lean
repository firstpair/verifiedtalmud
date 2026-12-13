import VerifiedTalmud.Catalog
/-! 4a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RavinaFullSpelling
open Catalog

def words : List String := ["אמר", "רבינא", "אם", "כן", "לימא", "קרא", "אן", "כסף", "מאי", "אין", "כסף", "אין", "כסף", "לאדון", "זה", "אבל", "יש", "כסף", "לאדון", "אחר", "ומאן", "ניהו", "אב"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «ravina-(i)» then atWords ["אמר", "רבינא"] else
  []

theorem premise :
    witness «ravina-(i)» = [0] ∧
    atWords ["אן", "כסף"] = [6] ∧
    atWords ["אין", "כסף"] = [9, 11] := by decide

theorem analysis :
    witness «ravina-(i)» = [0] ∧
    atWords ["אין", "כסף", "לאדון", "זה"] = [11] ∧
    atWords ["אבל", "יש", "כסף", "לאדון", "אחר"] = [15] ∧
    atWords ["ומאן", "ניהו", "אב"] = [20] := by decide

end Talmud.RavinaFullSpelling
