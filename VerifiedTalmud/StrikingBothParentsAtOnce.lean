import VerifiedTalmud.Catalog
/-! 16a:5–6. The first flag selects Rabbi Yehuda’s view, the second says both were struck at once. For Rabbi Yehuda he is liable only if at once; the first tanna holds him liable either way. On Rabbi Yoḥanan’s rule, a prohibition without an action carries no lashes. The flags say the prohibition involves an action and Rabbi Yoḥanan’s rule is applied. -/
namespace Talmud.StrikingBothParentsAtOnce
open Catalog

def paragraph5 : List String := ["סבר", "לה", "כאידך", "תנא", "דר'", "יהודה", "דתניא", "הכה", "זה", "וחזר", "והכה", "זה", "קילל", "זה", "וחזר", "וקילל", "זה", "הכה", "שניהם", "בבת", "אחת", "או", "קילל", "שניהם", "בבת", "אחת", "חייב", "רבי", "יהודה", "אומר", "בבת", "אחת", "חייב", "בזה", "אחר", "זה", "פטור"]
def paragraph6 : List String := ["ורבי", "יוחנן", "נמי", "הא", "ודאי", "לאו", "שאין", "בו", "מעשה", "הוא"]

def words : List String := paragraph5 ++ paragraph6
abbrev liableForBoth (yehudaView simultaneous : Bool) : Bool := !yehudaView || simultaneous
abbrev flogged (involvesAction yochananRule : Bool) : Bool := involvesAction || !yochananRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 5 = ["רבי", "יהודה", "אומר", "בבת", "אחת"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 3 = ["ורבי", "יוחנן", "נמי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 7 = ["בבת", "אחת", "חייב", "בזה", "אחר", "זה", "פטור"]) ∧
    (liableForBoth true true = true ∧ liableForBoth true false = false ∧ liableForBoth false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 7 = ["הא", "ודאי", "לאו", "שאין", "בו", "מעשה", "הוא"]) ∧
    (flogged false true = false ∧ flogged true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.StrikingBothParentsAtOnce
