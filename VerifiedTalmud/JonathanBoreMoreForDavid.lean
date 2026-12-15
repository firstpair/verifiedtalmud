import VerifiedTalmud.Catalog
/-! 16b:13. The flags mark the view that rebuke goes on only until reprimand, and a special fondness. The verse about Jonathan mentions hitting and cursing, which fits the other views. Jonathan’s special fondness for David led him to endure more than the law requires; without it, rebuke would stop at reprimand on this view. -/
namespace Talmud.JonathanBoreMoreForDavid
open Catalog

def words : List String := ["ולמ\"ד", "נזיפה", "הכתיב", "הכאה", "וקללה", "שאני", "התם", "דאגב", "חביבותא", "יתירא", "דהוה", "ביה", "ליהונתן", "בדוד", "מסר", "נפשיה", "טפי"]

abbrev endures (limitIsReprimand specialFondness : Bool) : Bool := !limitIsReprimand || specialFondness

def inPassage (p : Person) : Bool :=
  if p = «jonathan1» then decide ((words.drop 12).take 1 = ["ליהונתן"]) else
  if p = «king-david» then decide ((words.drop 13).take 1 = ["בדוד"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «jonathan1» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 2).take 3 = ["הכתיב", "הכאה", "וקללה"]) ∧
    (endures false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «jonathan1» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 7).take 10 = ["דאגב", "חביבותא", "יתירא", "דהוה", "ביה", "ליהונתן", "בדוד", "מסר", "נפשיה", "טפי"]) ∧
    (endures true true = true ∧ endures true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JonathanBoreMoreForDavid
