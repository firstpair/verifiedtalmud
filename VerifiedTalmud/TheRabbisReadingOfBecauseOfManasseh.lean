import VerifiedTalmud.Catalog
/-! 103a:1. Both inputs denote repentance. On this reading Manasseh failed to repent and the people followed his example. The contrasting reading on 102b attributes repentance to the king. This clause supplies the Rabbis’ side of the dispute. -/
namespace Talmud.TheRabbisReadingOfBecauseOfManasseh
open Catalog

def words : List String := ["בגלל", "מנשה", "דלא", "עבד", "תשובה"]

abbrev unrepentant465 (king people : Bool) := !king && !people

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 1).take 1 = ["מנשה"]) else
  false

theorem textualCase  :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 0).take 5 = ["בגלל", "מנשה", "דלא", "עבד", "תשובה"]) ∧
    (unrepentant465 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 2).take 3 = ["דלא", "עבד", "תשובה"]) ∧
    (unrepentant465 k false = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheRabbisReadingOfBecauseOfManasseh
