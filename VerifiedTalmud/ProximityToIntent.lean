import VerifiedTalmud.Catalog
/-! 32b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ProximityToIntent
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "מאי", "פטור", "מגלות", "דלא", "סגי", "ליה", "בגלות", "והיינו", "טעמא", "דרבי", "יוסי", "בר", "חנינא", "משום", "דהוי", "ליה", "שוגג", "קרוב", "למזיד"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rabbi-yose-b-chanina» then atWords ["יוסי", "בר", "חנינא"] else
  []

theorem exile :
    witness «rava» = [2] ∧
    atWords ["פטור", "מגלות"] = [4] ∧
    atWords ["דלא", "סגי", "ליה", "בגלות"] = [6] := by decide

theorem degree :
    witness «rava» = [2] ∧
    witness «rabbi-yose-b-chanina» = [13] ∧
    atWords ["והיינו", "טעמא", "דרבי"] = [10] ∧
    atWords ["שוגג", "קרוב", "למזיד"] = [19] := by decide

end Talmud.ProximityToIntent
