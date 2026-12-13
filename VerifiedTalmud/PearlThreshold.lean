import VerifiedTalmud.Catalog

namespace Talmud.PearlThreshold
open Catalog
set_option autoImplicit false

def essential (c t : Nat) := (c<t ∧ t≤c+10)

theorem interval (c t : Nat) (h : essential c t) : 0<t-c ∧ t-c≤10 := by
  unfold essential at *
  grind

theorem minimal (c t : Nat) (h : essential c t) (x : c+9<t) : t=c+10 := by
  unfold essential at *
  grind

end Talmud.PearlThreshold
