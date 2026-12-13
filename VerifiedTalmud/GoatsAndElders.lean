import VerifiedTalmud.Catalog
/-! 92b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GoatsAndElders
open Catalog

def words : List String := ["אלא", "תריץ", "הכי", "הפר", "פר", "טעון", "סמיכה", "ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה", "דברי", "רבי", "יהודה", "רבי", "שמעון", "אומר", "החי", "חי", "טעון", "סמיכה", "באהרן", "ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה", "באהרן", "אלא", "בזקנים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehudah-b-ilai» then atWords ["רבי", "יהודה"] else
  if p = «shimon-bar-yochai» then atWords ["רבי", "שמעון"] else
  if p = «aaron» then atWords ["באהרן"] else
  []

theorem premise :
    witness «rabbi-yehudah-b-ilai» = [14] ∧
    witness «shimon-bar-yochai» = [16] ∧
    atWords ["ואין", "שעירי", "עבודת", "כוכבים", "טעונין", "סמיכה"] = [7, 24] ∧
    atWords ["דברי", "רבי", "יהודה", "רבי", "שמעון", "אומר"] = [13] := by decide

theorem analysis :
    witness «shimon-bar-yochai» = [16] ∧
    witness «aaron» = [23, 30] ∧
    atWords ["חי", "טעון", "סמיכה", "באהרן"] = [20] ∧
    atWords ["באהרן", "אלא", "בזקנים"] = [30] := by decide

end Talmud.GoatsAndElders
