import VerifiedTalmud.Catalog
/-! 27b:6. In the objection, returning the purchase money makes the prior use of the synagogue look like a benefit attached to a loan. Only the concern raised here is modeled, with repayment and a benefit from occupation as its premises. -/
namespace Talmud.SynagogueOccupancyInterest
open Catalog

def words : List String := ["גמ׳", "ולר\"מ", "היכי", "דיירי", "בה", "הא", "הויא", "לה", "רבית"]

def interestObjection (paymentReturned occupancyBenefit : Bool) :=
  paymentReturned && occupancyBenefit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["ולר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 3 = ["היכי", "דיירי", "בה"]) ∧
    (interestObjection true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (returned used : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 4 = ["הא", "הויא", "לה", "רבית"]) ∧
    (interestObjection returned used = true ↔ returned = true ∧ used = true) := by
  refine ⟨by decide, ?_⟩
  cases returned <;> cases used <;> decide

end Talmud.SynagogueOccupancyInterest
