import VerifiedTalmud.Catalog

namespace Talmud.PartiallyTithedHeaps
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 2:1:10.
MODELING: Model the two partially tithed heaps in Eleazar's report from Hiyya. Paid amounts and original obligations are measured in common units. Keep the analogy to fig cakes distinct. -/

def twoHeaps (p : Person) (first : Nat) (second : Nat) (paidOne : Nat) (paidTwo : Nat) := p=«rabbi-chiyya» ∧ 0<paidOne ∧ paidOne<first ∧ 0<paidTwo ∧ paidTwo<second

theorem residualAccounting (first : Nat) (second : Nat) (paidOne : Nat) (paidTwo : Nat) : twoHeaps «rabbi-chiyya» first second paidOne paidTwo → (first-paidOne)+(second-paidTwo)=first+second-(paidOne+paidTwo) := by
  unfold twoHeaps at *
  grind

theorem whyAnAggregateCanMislead (first : Nat) (second : Nat) (paidOne : Nat) (paidTwo : Nat) : twoHeaps «rabbi-chiyya» first second paidOne paidTwo → first+second-(paidOne+paidTwo)>first-paidOne := by
  unfold twoHeaps at *
  grind

end Talmud.PartiallyTithedHeaps
