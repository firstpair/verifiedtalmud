import VerifiedTalmud.Catalog

namespace Talmud.FestivalMourning
open Catalog
set_option autoImplicit false

def remaining (p : Person) (b f r : Nat) := p=«rabbi-elazar-b-pedat» ∧ (b+f≤30 ∧ r+b+f=30)

theorem credit (b f r : Nat) (h : remaining «rabbi-elazar-b-pedat» b f r) : 30-b-r=f ∧ (r<30-b ↔ f>0) := by
  unfold remaining at *
  grind

theorem threshold (f r : Nat) (h : remaining «rabbi-elazar-b-pedat» 2 f r) (k : f>0) : r<28 ∧ 2+f≥3 := by
  unfold remaining at *
  grind

end Talmud.FestivalMourning
