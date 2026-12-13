import VerifiedTalmud.Catalog

namespace Talmud.PersonalAndPropertyLoss
open Catalog

/- SOURCE: Bava Kamma 27a:7.
MODELING: Rabba distinguishes the personal case from the garment case. Count separate instances of the two reported outcomes without extending the rule to mixed claims. -/

def cases (p : Person) (garment : Nat) (paid : Nat) := p=«rabbah-b-nachmani» ∧ paid=garment

theorem inferringExemptCases (personal : Nat) (garment : Nat) (paid : Nat) : cases «rabbah-b-nachmani» garment paid → personal+garment-paid=personal := by
  unfold cases at *
  grind

theorem majorityCondition (personal : Nat) (garment : Nat) (paid : Nat) : cases «rabbah-b-nachmani» garment paid → (personal+garment<2*paid ↔ personal<garment) := by
  unfold cases at *
  grind

end Talmud.PersonalAndPropertyLoss
