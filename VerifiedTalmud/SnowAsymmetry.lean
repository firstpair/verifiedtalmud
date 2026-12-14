import VerifiedTalmud.Catalog

namespace Talmud.SnowAsymmetry
open Catalog
set_option autoImplicit false

def effects (t n u : Nat) := (0<t ∧ t<n ∧ u=t)

theorem partial_result (t n u : Nat) (x : effects t n u) : 0<n-u ∧ n-u+t=n := by
  unfold effects at *
  grind

theorem purification (t n u : Nat) (x : effects t n u) (k : Nat) (h : 0<k ∧ k<u) : 0<u-k ∧ u-k<n := by
  unfold effects at *
  grind

end Talmud.SnowAsymmetry
