import VerifiedTalmud.Catalog

namespace Talmud.FormerSpouse
open Catalog
set_option autoImplicit false

def award (p : Person) (t f s : Nat) := p=«rav-pappa» ∧ (f=t ∧ f+s=t)

theorem divorce (t f s : Nat) (x : award «rav-pappa» t f s) : s=0 ∧ (f=s ↔ t=0) := by
  unfold award at *
  grind

theorem growth (t f s u : Nat) (x : award «rav-pappa» t f s) : award «rav-pappa» (t+u) f (s+u) ↔ u=0 := by
  unfold award at *
  grind

end Talmud.FormerSpouse
