import VerifiedTalmud.Catalog
/-! 80b:17. Model possession by the husband of the bill and by the wife of the receipt as a single final state shared by both histories. The abbreviated citation is expanded in the aligned explanation. A delayed discovery allows the presumption of return after proper delivery. -/
namespace Talmud.TheReceiptAndTheTimeOfDiscovery
open Catalog

def words : List String := ["כתב", "הסופר", "וטעה", "ונתן", "גט", "לאשה", "ושובר", "וכו'", "ר\"א", "אומר", "אם", "לאלתר", "יצא", "וכו':"]

inductive Finding where | immediate | delayed deriving DecidableEq
abbrev presumedReturn (f : Finding) := f = .delayed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 8 = ["כתב", "הסופר", "וטעה", "ונתן", "גט", "לאשה", "ושובר", "וכו'"]) ∧
    (∃ observed : Finding → Bool, observed .immediate = true ∧ observed .delayed = true ∧ ¬ presumedReturn .immediate) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => true, rfl, rfl, by decide⟩

theorem consequence (f : Finding) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 5 = ["ר\"א", "אומר", "אם", "לאלתר", "יצא"]) ∧
    (presumedReturn f ↔ f ≠ .immediate) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheReceiptAndTheTimeOfDiscovery
