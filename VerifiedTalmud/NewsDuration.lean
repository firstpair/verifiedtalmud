import VerifiedTalmud.Catalog

namespace Talmud.NewsDuration
open Catalog
set_option autoImplicit false

def mourning (p : Person) (t d : Nat) := p=«rabi» ∧ (t<d)

theorem comparison (t d : Nat) : (mourning «rabi» t d ∧ t≠0) ↔ 1≤t ∧ t<d := by
  unfold mourning at *
  grind

theorem delay (t d k : Nat) : (¬mourning «rabi» t d ∧ mourning «rabi» t (d+k)) ↔ d≤t ∧ t-d<k := by
  unfold mourning at *
  grind

end Talmud.NewsDuration
