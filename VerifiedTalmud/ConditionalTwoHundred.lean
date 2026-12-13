import VerifiedTalmud.Catalog

namespace Talmud.ConditionalTwoHundred
open Catalog

/- SOURCE: Gittin 74b:18.
MODELING: Rava infers a consent test from Hillel's ordinance. Assume an exact payment condition and treat multiple installments as one tender, without deciding excess payment. -/

def passes (p : Person) (amount : Nat) (consent : Prop) := p=rava ∧ amount=200 ∧ consent

theorem makingUpAShortfall (amount : Nat) (extra : Nat) (consent : Prop) : consent → amount<200 → (passes rava (amount+extra) consent ↔ extra=200-amount) := by
  unfold passes at *
  grind

theorem amountCannotCureRefusal (consent : Prop) : (∀ n, ¬passes rava n consent) ↔ ¬consent := by
  unfold passes
  constructor
  · intro h; specialize h 200; grind
  · grind

end Talmud.ConditionalTwoHundred
