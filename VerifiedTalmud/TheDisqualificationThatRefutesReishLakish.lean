import VerifiedTalmud.Catalog
/-! 34b:1. The preceding line treats the extra species as disobedience. The opening word here adds that the offering is invalid. He treats the species instruction as the preferred manner and denies a transgression. The finding of disobedience contradicts that denial independently of validity. -/
namespace Talmud.TheDisqualificationThatRefutesReishLakish
open Catalog

def words : List String := ["ופסול", "תיובתא", "דריש", "לקיש", "תיובתא:"]

abbrev verdict497 (transgressed invalid : Bool) := (transgressed, invalid)
abbrev compatible497 (v : Bool × Bool) := !v.1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["ופסול", "תיובתא", "דריש", "לקיש", "תיובתא:"]) ∧
    (verdict497 true true = (true,true) ∧ compatible497 (verdict497 true true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 4 = ["תיובתא", "דריש", "לקיש", "תיובתא:"]) ∧
    (compatible497 (verdict497 true i) = false ∧ compatible497 (verdict497 false i) = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheDisqualificationThatRefutesReishLakish
