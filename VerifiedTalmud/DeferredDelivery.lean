import VerifiedTalmud.Catalog

namespace Talmud.DeferredDelivery
open Catalog

/- SOURCE: Bava Metzia 13a:7–10.
MODELING: For the issue raised against Abaye, distinguish eventual receipt from the time assigned to acquisition by signature. Compare a hypothetical delivery-date rule when both events occur. -/

def relation (p : Person) (signing : Nat) (acquisition : Nat) (received : Prop) := p=abaye ∧ received ∧ acquisition=signing

def current (delivery : Nat) (acquisition : Nat) (received : Prop) := received ∧ acquisition=delivery

theorem earlierEffect (signing : Nat) (delivery : Nat) (acquisition : Nat) (received : Prop) : relation abaye signing acquisition received → signing<delivery → acquisition<delivery ∧ ¬current delivery acquisition received := by
  unfold relation current at *
  grind

theorem coincidenceCondition (signing : Nat) (delivery : Nat) (received : Prop) : received → ((∀ n : Nat, relation abaye signing n received ↔ current delivery n received) ↔ signing=delivery) := by
  unfold relation current
  intro h
  constructor
  · intro g; have z := g signing; grind
  · grind

end Talmud.DeferredDelivery
