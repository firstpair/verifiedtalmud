import VerifiedTalmud.Catalog

namespace Talmud.WhiteFigOffset
open Catalog
set_option autoImplicit false

def cycle (p : Person) (f h : Nat) := p=«rabbi-shimon-b-lakish» ∧ h=f+2

theorem recover (f h : Nat) (a : cycle «rabbi-shimon-b-lakish» f h) : h-2=f ∧ h≠f := by
  unfold cycle at *
  grind

theorem sabbatical (f h k : Nat) (a : cycle «rabbi-shimon-b-lakish» f h) : f=7*k ↔ h=7*k+2 := by
  unfold cycle at *
  grind

end Talmud.WhiteFigOffset
