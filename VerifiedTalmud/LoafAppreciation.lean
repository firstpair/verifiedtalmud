import VerifiedTalmud.Catalog

namespace Talmud.LoafAppreciation
open Catalog

/- SOURCE: Bava Metzia 75a:3.
MODELING: Hillel’s concern is appreciation on an unpriced loaf. Assume settlement at initial value when priced and later loaf value otherwise. -/

def settlement (p : Person) (initial : Nat) (later : Nat) (paid : Nat) (fixedPrice : Prop) := p=Person.hillel ∧ ((fixedPrice ∧ paid=initial) ∨ (¬fixedPrice ∧ paid=later))

theorem positiveExcess (initial : Nat) (later : Nat) (paid : Nat) (fixedPrice : Prop) : settlement Person.hillel initial later paid fixedPrice → (initial<paid ↔ ¬fixedPrice ∧ initial<later) := by
  unfold settlement at *
  grind

theorem oneUnitTest (initial : Nat) (later : Nat) (paid : Nat) (fixedPrice : Prop) : settlement Person.hillel initial later paid fixedPrice → later=initial+1 → (paid-initial=0 ↔ fixedPrice) := by
  unfold settlement at *
  grind

end Talmud.LoafAppreciation
