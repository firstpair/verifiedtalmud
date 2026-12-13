import VerifiedTalmud.Catalog

namespace Talmud.PaymentAfterOath
open Catalog

/- SOURCE: Bava Kamma 108b:3.
MODELING: Compare the proposed clause readings in the post-oath payment case. Assume exactly one recipient, owner or keeper, for the contested recovery. -/

def later (oathTime : Nat) (paymentTime : Nat) := oathTime<paymentTime

def first (p : Person) (oathTime : Nat) (paymentTime : Nat) (owner : Prop) := p=abaye ∧ (oathTime<paymentTime → owner)

def second (p : Person) (oathTime : Nat) (paymentTime : Nat) (owner : Prop) := p=rava ∧ (oathTime<paymentTime → ¬owner)

theorem noSharedAward (oathTime : Nat) (paymentTime : Nat) (owner : Prop) : first abaye oathTime paymentTime owner ∧ second rava oathTime paymentTime owner ↔ paymentTime≤oathTime := by
  unfold first second at *
  grind

theorem paymentLag (oathTime : Nat) (owner : Prop) : ∀ n, 0<n → ((first abaye oathTime (oathTime+n) owner ↔ owner) ∧ (second rava oathTime (oathTime+n) owner ↔ ¬owner)) := by
  unfold first second at *
  grind

end Talmud.PaymentAfterOath
