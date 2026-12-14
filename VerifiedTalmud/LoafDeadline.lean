import VerifiedTalmud.Catalog

namespace Talmud.LoafDeadline
open Catalog

/- SOURCE: Makkot 15b:6.
MODELING: Model first eating by a finite time with an exclusive deadline. The shared consequence is exemption from lashes upon nonperformance. Do not infer liability from timely performance or import the different reasons on the next side. -/

def shared (p q : Person) (endDay eating : Nat) (liable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ q=«rabbi-shimon-b-lakish» ∧ (endDay≤eating → ¬liable)

theorem delayPreservesExemption (endDay : Nat) (eating : Nat) (liable : Prop) : endDay≤eating → ∀ n : Nat, shared «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» endDay (eating+n) liable ↔ ¬liable := by
  unfold shared at *
  grind

theorem whenThePremiseEnds (endDay : Nat) (eating : Nat) : 0<endDay → endDay≤eating → ∀ n : Nat, shared «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» endDay (eating-n) True ↔ eating-endDay<n := by
  unfold shared at *
  grind

end Talmud.LoafDeadline
