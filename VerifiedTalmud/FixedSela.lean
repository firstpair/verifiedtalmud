import VerifiedTalmud.Catalog

namespace Talmud.FixedSela
open Catalog
set_option autoImplicit false

def valuation (v s r : Nat) := (s=50 ∧ r=v)

theorem gap (v s r : Nat) (x : valuation v s r) : (s<r ↔ 50<v) ∧ (r<s ↔ v<50) := by
  unfold valuation at *
  grind

theorem offset (a b s t u v : Nat) (x : valuation a s u) (y : valuation b t v) (h : a<50) : (s+t=u+v ↔ b=100-a) ∧ (s+t=u+v → b>50) := by
  unfold valuation at *
  grind

end Talmud.FixedSela
