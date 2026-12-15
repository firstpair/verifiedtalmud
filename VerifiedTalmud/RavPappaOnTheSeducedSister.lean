import VerifiedTalmud.Catalog
/-! 74a:1. The flag marks that the young woman was seduced. Rav Pappa says the mishna speaks of a seduced woman. The flags mark that she was seduced and that she is not saved at the cost of the seducer’s life. A seduced woman is not saved by killing him, so the fine stands by all opinions. -/
namespace Talmud.RavPappaOnTheSeducedSister
open Catalog

def words : List String := ["רב", "פפא", "אמר", "במפותה", "ודברי", "הכל"]

abbrev allAgree (p : Person) (seduced : Bool) : Bool := decide (p = «rav-pappa») && seduced
abbrev finePaid (seduced notSaved : Bool) : Bool := seduced && notSaved

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["רב", "פפא", "אמר", "במפותה"]) ∧
    (allAgree «rav-pappa» s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s n : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 3 = ["במפותה", "ודברי", "הכל"]) ∧
    (finePaid s n = true ↔ s = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

end Talmud.RavPappaOnTheSeducedSister
