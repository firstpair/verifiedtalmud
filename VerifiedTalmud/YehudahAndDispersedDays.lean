import VerifiedTalmud.Catalog
/-! 10b:1. The Sages count from the second birth regardless of the direction of the consequence. At this stage the inference counts the second offspring for a stringency alone. -/
namespace Talmud.YehudahAndDispersedDays
open Catalog

def words : List String := ["מפוזרין", "הא", "אמרי", "רבנן", "לולד", "שני", "מניא", "אלא", "לאו", "ר'", "יהודה", "היא", "וש\"מ", "חומרא", "אית", "ליה", "קולא", "לית", "ליה"]

abbrev reckonSecond (yehudah stringent : Bool) := !yehudah || stringent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 6 = ["הא", "אמרי", "רבנן", "לולד", "שני", "מניא"]) ∧
    (reckonSecond false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["חומרא", "אית", "ליה", "קולא", "לית", "ליה"]) ∧
    ((reckonSecond true s ≠ reckonSecond false s) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YehudahAndDispersedDays
