import VerifiedTalmud.Catalog
/-! 68a:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.VowsBetweenSpouses
open Catalog

def words : List String := ["מוקים", "לאידך", "דרבא", "ורבא", "האי", "דתני", "דבי", "רבי", "ישמעאל", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לומר", "שהבעל", "מיפר", "נדרים", "שבינו", "לבינה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["ורבא"] else
  if p = «rabbi-yishmael-b-elisha» then atWords ["רבי", "ישמעאל"] else
  []

theorem premise :
    witness «rava» = [3] ∧
    witness «rabbi-yishmael-b-elisha» = [7] ∧
    atWords ["האי", "דתני", "דבי", "רבי", "ישמעאל", "מאי", "עביד", "ליה"] = [4] := by decide

theorem analysis :
    witness «rava» = [3] ∧
    witness «rabbi-yishmael-b-elisha» = [7] ∧
    atWords ["שהבעל", "מיפר", "נדרים", "שבינו", "לבינה"] = [15] := by decide

end Talmud.VowsBetweenSpouses
