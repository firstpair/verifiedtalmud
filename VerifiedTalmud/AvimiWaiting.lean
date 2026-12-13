import VerifiedTalmud.Catalog

namespace Talmud.AvimiWaiting
open Catalog

/- SOURCE: Kiddushin 31b:3.
MODELING: Order Avimi's water errand and his father's sleep. Assume the request preceded sleep and he returned while the father slept. -/

def sequence (p : Person) (request : Nat) (arrival : Nat) (waking : Nat) (sleepStart : Nat) := p=«avimi-b-abbahu» ∧ request≤sleepStart ∧ sleepStart≤arrival ∧ arrival<waking

theorem delayComponents (request : Nat) (arrival : Nat) (waking : Nat) (sleepStart : Nat) : sequence «avimi-b-abbahu» request arrival waking sleepStart → waking-request=(arrival-request)+(waking-arrival) ∧ arrival-request<waking-request := by
  unfold sequence at *
  grind

theorem timeAlreadyAsleep (request : Nat) (arrival : Nat) (waking : Nat) (sleepStart : Nat) : sequence «avimi-b-abbahu» request arrival waking sleepStart → (waking-arrival<waking-sleepStart ↔ sleepStart<arrival) := by
  unfold sequence at *
  grind

end Talmud.AvimiWaiting
