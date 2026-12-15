import VerifiedTalmud.Catalog
/-! 26a:1. The flags record attribution to Pappa in this explanation. Leave the identity of the particular statement open. Both assignments witness the textual ambiguity, independently of the preceding retraction proposal. -/
namespace Talmud.OneOfTheTwoStatementsIsPappas
open Catalog

def words : List String := ["חדא", "מינייהו", "רב", "פפא", "אמרה:"]

abbrev oneOfTwo (first second : Bool) := first ≠ second
abbrev speaker := «rav-pappa»

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["חדא", "מינייהו", "רב", "פפא", "אמרה:"]) ∧
    (speaker = «rav-pappa» ∧ (oneOfTwo a b ↔ b = !a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["חדא", "מינייהו", "רב", "פפא", "אמרה:"]) ∧
    (oneOfTwo true false ∧ oneOfTwo false true ∧ ¬ oneOfTwo true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneOfTheTwoStatementsIsPappas
