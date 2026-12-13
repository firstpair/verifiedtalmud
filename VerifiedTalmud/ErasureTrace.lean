import VerifiedTalmud.Catalog

namespace Talmud.ErasureTrace
open Catalog
set_option autoImplicit false

def trace (p : Person) (t w n : Nat) := p=«shmuel-(amora)» ∧ (t=1+n ∧ w=1)

theorem comparison (t w n : Nat) (x : trace «shmuel-(amora)» t w n) : t-w=n ∧ (t=w ↔ n=0) := by
  unfold trace at *
  grind

theorem joint (t w n k : Nat) (x : trace «shmuel-(amora)» t w n) : (t+k=w+k ↔ n=0) ∧ (k>0 → ¬trace «shmuel-(amora)» (t+k) (w+k) n) := by
  unfold trace at *
  grind

end Talmud.ErasureTrace
