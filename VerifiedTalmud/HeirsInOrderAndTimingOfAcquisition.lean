import VerifiedTalmud.Catalog
/-! 38b:21–22. Compare the actual wording with the explicitly rejected reversal. Use false for the opening clause where acquisition was during the wait for levirate marriage. -/
namespace Talmud.HeirsInOrderAndTimingOfAcquisition
open Catalog

def paragraph21 : List String := ["אמר", "רב", "אשי", "מתני'", "נמי", "דיקא", "דקתני", "יחלוקו", "יורשי", "הבעל", "עם", "יורשי", "האב", "ולא", "קתני", "יורשי", "האב", "עם", "יורשי", "הבעל", "ש\"מ"]
def paragraph22 : List String := ["אביי", "אמר", "רישא", "דנפלו", "לה", "כשהיא", "שומרת", "יבם", "סיפא", "דנפלו", "לה", "כשהיא", "תחתיו", "דבעל"]

def words : List String := paragraph21 ++ paragraph22
abbrev statedOrder := (paragraph21.drop 8).take 5
abbrev reversedOrder := (paragraph21.drop 15).take 5
abbrev acquiredWhileMarried (laterClause : Bool) := if laterClause then true else false

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «abaye» then decide ((words.drop 21).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "אשי"] ∧
     (words.drop 7).take 6 = ["יחלוקו", "יורשי", "הבעל", "עם", "יורשי", "האב"] ∧
     (words.drop 13).take 7 = ["ולא", "קתני", "יורשי", "האב", "עם", "יורשי", "הבעל"]) ∧
    (statedOrder.drop 3 = ["יורשי","האב"] ∧ reversedOrder.drop 3 = ["יורשי","הבעל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 14 = ["אביי", "אמר", "רישא", "דנפלו", "לה", "כשהיא", "שומרת", "יבם", "סיפא", "דנפלו", "לה", "כשהיא", "תחתיו", "דבעל"]) ∧
    (acquiredWhileMarried false = false ∧ acquiredWhileMarried true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeirsInOrderAndTimingOfAcquisition
