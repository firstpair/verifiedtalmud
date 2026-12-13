import VerifiedTalmud.Catalog

namespace Talmud.AddedFifthCase
open Catalog

/- SOURCE: Keritot 7a:1–3.
MODELING: Consider only principal and the added fifth on inadvertent teruma consumption. Parameterize the positive surcharge to avoid deciding its denominator. -/

def meir (p : Person) (principal : Nat) (fifth : Nat) (payment : Nat) (disqualified : Prop) := p=«rabbi-meir» ∧ ((disqualified ∧ payment=principal+fifth) ∨ (¬disqualified ∧ payment=principal))

def sages (principal : Nat) (payment : Nat) := payment=principal

theorem observableDifference (principal : Nat) (fifth : Nat) (payment : Nat) (disqualified : Prop) : 0<fifth → meir «rabbi-meir» principal fifth payment disqualified → (¬sages principal payment ↔ disqualified) := by
  unfold meir sages at *
  grind

theorem recoveringSurcharge (principal : Nat) (fifth : Nat) (payment : Nat) (disqualified : Prop) : meir «rabbi-meir» principal fifth payment disqualified ∨ sages principal payment → principal<payment → meir «rabbi-meir» principal fifth payment disqualified ∧ disqualified ∧ fifth=payment-principal := by
  unfold meir sages at *
  grind

end Talmud.AddedFifthCase
