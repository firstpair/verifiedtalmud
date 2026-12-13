import VerifiedTalmud.Catalog

namespace Talmud.CharityJudgment
open Catalog
set_option autoImplicit false

def payment (p : Person) (d k g : Nat) := p=«king-david» ∧ (k=d ∧ g=k)

theorem receipt (d k g : Nat) (h : payment «king-david» d k g) (x : 0<d) : g=d ∧ k+g>d := by
  unfold payment at *
  grind

theorem net (d k g b : Nat) (h : payment «king-david» d k g) (x : k≤b) : b-k+g=b ∧ (b-k=b ↔ d=0) := by
  unfold payment at *
  grind

end Talmud.CharityJudgment
