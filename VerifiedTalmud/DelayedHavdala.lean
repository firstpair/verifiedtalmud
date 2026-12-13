import VerifiedTalmud.Catalog

namespace Talmud.DelayedHavdala
open Catalog
set_option autoImplicit false

def makeup (p : Person) (d : Nat) := p=«rav-zera» ∧ (1≤d ∧ d<4)

theorem divide (d : Nat) (a : 1≤d) (b : d≤6) : (makeup «rav-zera» d ↔ ¬makeup «rav-zera» (7-d)) ∧ (¬makeup «rav-zera» d ↔ 4≤d) := by
  unfold makeup at *
  grind

theorem remaining (d k : Nat) (h : makeup «rav-zera» d) : (makeup «rav-zera» (d+k) ↔ k≤3-d) ∧ ¬makeup «rav-zera» (d+(4-d)) := by
  unfold makeup at *
  grind

end Talmud.DelayedHavdala
