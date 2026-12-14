import VerifiedTalmud.Catalog

namespace Talmud.PairedEquality
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:9:2–4.
MODELING: Use an integer-valued common attribute of two items. The stated interpretation requires matching, beyond selecting two. No attribute is specified by the model. -/

def matchPair (left : Nat) (right : Nat) (total : Nat) := left=right ∧ total=left+right

theorem evenAggregate (left : Nat) (right : Nat) (total : Nat) : matchPair left right total → ∀ n : Nat, total≠2*n+1 := by
  unfold matchPair at *
  grind

theorem noChoiceOfSplit (left : Nat) (right : Nat) (total : Nat) : matchPair left right total → ∀ a b : Nat, matchPair a b total → a=left ∧ b=right := by
  unfold matchPair at *
  grind

end Talmud.PairedEquality
