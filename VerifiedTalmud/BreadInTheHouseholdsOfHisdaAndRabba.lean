import VerifiedTalmud.Catalog
/-! 28a:15. The Boolean in the pair marks reported abundance, illustrated by the food available even for dogs. Rabba’s household lacked sufficient barley bread for people. The association between kind and abundance is confined to these two reports. -/
namespace Talmud.BreadInTheHouseholdsOfHisdaAndRabba
open Catalog

def words : List String := ["בי", "רב", "חסדא", "סמידא", "לכלבי", "ולא", "מתבעי", "בי", "רבה", "נהמא", "דשערי", "לאינשי", "ולא", "משתכח"]

inductive Bread where | fine | barley deriving DecidableEq
abbrev report (hisda : Bool) := if hisda then (Bread.fine,true) else (Bread.barley,false)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["בי", "רב", "חסדא", "סמידא", "לכלבי", "ולא", "מתבעי"]) ∧
    (report true = (.fine,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 7 = ["בי", "רבה", "נהמא", "דשערי", "לאינשי", "ולא", "משתכח"]) ∧
    ((report h).1 = .barley ↔ (report h).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BreadInTheHouseholdsOfHisdaAndRabba
