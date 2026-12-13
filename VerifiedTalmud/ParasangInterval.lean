import VerifiedTalmud.Catalog

namespace Talmud.ParasangInterval
open Catalog

/- SOURCE: Berakhot 23a:3–4.
MODELING: Use Sheshet’s version of the one-parasang time threshold and a uniformly diminishing time budget. Test validity after the fact only. -/

def test (p : Person) (duration : Nat) (capacity : Nat) := p=«rav-sheshet» ∧ duration≤capacity

theorem remainingMargin (duration : Nat) (capacity : Nat) (spent : Nat) : 0<duration → test «rav-sheshet» duration capacity → (test «rav-sheshet» duration (capacity-spent) ↔ spent≤capacity-duration) := by
  unfold test at *
  grind

theorem oneTick (duration : Nat) (capacity : Nat) : ¬test «rav-sheshet» duration capacity ∧ test «rav-sheshet» duration (capacity+1) ↔ capacity+1=duration := by
  unfold test at *
  grind

end Talmud.ParasangInterval
