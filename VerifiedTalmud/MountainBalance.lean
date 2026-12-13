import VerifiedTalmud.Catalog

namespace Talmud.MountainBalance
open Catalog
set_option autoImplicit false

def remaining (p : Person) (g e : Nat) := p=«rabbi-yonatan» ∧ (g+24000=e)

theorem balance (g e k : Nat) (x : remaining «rabbi-yonatan» g e) : (g+k=e ↔ k=24000) ∧ (k<24000 → g+k<e) := by
  unfold remaining at *
  grind

theorem missing (g e t : Nat) (x : remaining «rabbi-yonatan» g e) (h : t≥40000) : (g+(t-40000)=e ↔ t=64000) := by
  unfold remaining at *
  grind

end Talmud.MountainBalance
