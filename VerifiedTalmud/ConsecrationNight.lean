import VerifiedTalmud.Catalog

namespace Talmud.ConsecrationNight
open Catalog
set_option autoImplicit false

def timing (p : Person) (c s d : Nat) := p=«rami-b-hama» ∧ (c≤s ∧ d≤s)

theorem night (c s d : Nat) (x : timing «rami-b-hama» c s d) (h : c<d) : c<s ∧ d-c≤s-c := by
  unfold timing at *
  grind

theorem first (c d : Nat) (x : c≤d) : timing «rami-b-hama» c d d ∧ (∀ s, timing «rami-b-hama» c s d → d≤s) := by
  unfold timing at *
  grind

end Talmud.ConsecrationNight
