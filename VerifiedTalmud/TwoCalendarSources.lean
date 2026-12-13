import VerifiedTalmud.Catalog
/-! 101b:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoCalendarSources
open Catalog

def words : List String := ["מאי", "טעמא", "אמר", "אביי", "שבת", "קביעא", "וקיימא", "יום", "הכפורים", "בי", "דינא", "דקא", "קבעי", "ליה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  []

theorem weekly :
    witness «abaye» = [3] ∧
    atWords ["מאי", "טעמא"] = [0] ∧
    atWords ["שבת", "קביעא", "וקיימא"] = [4] := by decide

theorem court :
    witness «abaye» = [3] ∧
    atWords ["יום", "הכפורים"] = [7] ∧
    atWords ["בי", "דינא", "דקא", "קבעי", "ליה"] = [9] := by decide

end Talmud.TwoCalendarSources
