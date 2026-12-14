import VerifiedTalmud.Catalog

namespace Talmud.DraggingPurseTiming
open Catalog
set_option autoImplicit false

def objection (p : Person) (t s : Nat) (f l : Prop) := p=«rav-bivi-b-abaye» ∧ (t≤s ∧ (l ↔ t<s) ∧ (f → t<s))

theorem simultaneous (t s : Nat) (f l : Prop) (x : objection «rav-bivi-b-abaye» t s f l) (k : ¬l) : t=s ∧ ¬f := by
  unfold objection at *
  grind

theorem delay (t s d : Nat) (f l : Prop) (x : objection «rav-bivi-b-abaye» t s f l) (h : t+d=s) : (l ↔ 0<d) ∧ (f → 1≤d) := by
  unfold objection at *
  grind

end Talmud.DraggingPurseTiming
