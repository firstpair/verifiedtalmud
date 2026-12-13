import VerifiedTalmud.Catalog

namespace Talmud.SunsetPrayerRisk
open Catalog

/- SOURCE: Berakhot 29b:9.
MODELING: Take Johanan's preferred moment before sunset and interpret the western concern as a possible delay past an exclusive deadline. No duration of the window is assumed. -/

def target (p : Person) (preferred : Nat) (deadline : Nat) := p=«rabbi-yochanan-b-napacha» ∧ preferred<deadline

def missed (preferred : Nat) (delay : Nat) (deadline : Nat) := deadline≤preferred+delay

theorem criticalDelay (preferred : Nat) (delay : Nat) (deadline : Nat) : target «rabbi-yochanan-b-napacha» preferred deadline → (missed preferred delay deadline ↔ deadline-preferred≤delay) := by
  unfold target missed at *
  grind

theorem robustScheduling (preferred : Nat) (deadline : Nat) : target «rabbi-yochanan-b-napacha» preferred deadline → ∀ n, (∀ d, d≤n → ¬missed preferred d deadline) ↔ n<deadline-preferred := by
  unfold target missed
  intro h n
  constructor
  · intro a; specialize a n; grind
  · grind

end Talmud.SunsetPrayerRisk
