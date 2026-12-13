import VerifiedTalmud.Catalog

namespace Talmud.UllaTransport
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:3:15.
MODELING: Model Ulla's objection by comparing presence at death with later burial, assuming continuous presence from arrival and one common timeline. No inference about spiritual effects. -/

def present (p : Person) (death : Nat) (arrival : Nat) := p=«ulla» ∧ arrival≤death

def interred (arrival : Nat) (burial : Nat) := arrival≤burial

theorem asymmetricImplication (death : Nat) (arrival : Nat) (burial : Nat) : death<burial → (present «ulla» death arrival → interred arrival burial) ∧ ((interred arrival burial → present «ulla» death arrival) ↔ arrival≤death ∨ burial<arrival) := by
  unfold present interred at *
  grind

theorem transportInterval (death : Nat) (arrival : Nat) (burial : Nat) : interred arrival burial ∧ ¬present «ulla» death arrival ↔ death<arrival ∧ arrival≤burial := by
  unfold present interred at *
  grind

end Talmud.UllaTransport
