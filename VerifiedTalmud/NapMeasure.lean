import VerifiedTalmud.Catalog

namespace Talmud.NapMeasure
open Catalog
set_option autoImplicit false

def brief (p : Person) (t : Nat) := p=«rami-b-yechezkel» ∧ (t≤100)

theorem joint (t u : Nat) (x : brief «rami-b-yechezkel» t) (y : brief «rami-b-yechezkel» u) : (brief «rami-b-yechezkel» (t+u) ↔ u≤100-t) ∧ t+u≤200 := by
  unfold brief at *
  grind

theorem placement (t u : Nat) (x : brief «rami-b-yechezkel» t) (y : ¬(brief «rami-b-yechezkel» u)) : t<u ∧ ¬(brief «rami-b-yechezkel» (t+u)) := by
  unfold brief at *
  grind

end Talmud.NapMeasure
