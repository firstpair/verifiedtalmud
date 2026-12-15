import VerifiedTalmud.Catalog
/-! 50b:14. Rabba (Rabbah bar Naḥmani): what cannot take effect one after the other does not take effect when done at once; flags: valid in sequence, done simultaneously. Abaye raises an objection to it from a baraita; the rule itself only restricts simultaneous acts, so a single act on its own is unaffected while a simultaneous one stands or falls with the sequential test. -/
namespace Talmud.RabbaSequentialAndSimultaneous
open Catalog

def words : List String := ["גופא", "אמר", "רבה", "כל", "שאינו", "בזה", "אחר", "זה", "אפי'", "בבת", "אחת", "אינו", "איתיביה", "אביי"]

abbrev takesEffect (validInSequence simultaneous : Bool) : Bool := validInSequence || !simultaneous

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 12 = ["גופא", "אמר", "רבה", "כל", "שאינו", "בזה", "אחר", "זה", "אפי'", "בבת", "אחת", "אינו"]) ∧
    (takesEffect a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["בבת", "אחת", "אינו", "איתיביה", "אביי"]) ∧
    (takesEffect false false = true ∧ takesEffect false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbaSequentialAndSimultaneous
