import VerifiedTalmud.Catalog

namespace Talmud.QueueWithoutPreference
open Catalog

/- SOURCE: Sanhedrin 8a:2.
MODELING: Test the precedence gloss on Resh Lakish using distinct hearing slots and no other priority grounds. Earlier small claims may not be displaced by value. -/

def protectedOrder (p : Person) (smallArrival : Nat) (largeArrival : Nat) (smallSlot : Nat) (largeSlot : Nat) := p=«rabbi-shimon-b-lakish» ∧ smallSlot≠largeSlot ∧ (smallArrival<largeArrival → smallSlot<largeSlot)

theorem forbiddenOrder (smallArrival : Nat) (largeArrival : Nat) (smallSlot : Nat) (largeSlot : Nat) : largeSlot<smallSlot → (protectedOrder «rabbi-shimon-b-lakish» smallArrival largeArrival smallSlot largeSlot ↔ largeArrival≤smallArrival) := by
  unfold protectedOrder at *
  grind

theorem delayCost (smallArrival : Nat) (largeArrival : Nat) (smallSlot : Nat) (largeSlot : Nat) : protectedOrder «rabbi-shimon-b-lakish» smallArrival largeArrival smallSlot largeSlot → smallArrival<largeArrival → ∀ t, t≤smallSlot → t+1≤largeSlot := by
  unfold protectedOrder at *
  grind

end Talmud.QueueWithoutPreference
