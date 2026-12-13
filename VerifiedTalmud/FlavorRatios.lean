import VerifiedTalmud.Catalog

namespace Talmud.FlavorRatios
open Catalog
set_option autoImplicit false

def ratio (p : Person) (f n : Nat) := p=«bar-pedaiah» ∧ (60*f≤n ∨ 100*f≤n)

theorem interval (f n : Nat) (h : ratio «bar-pedaiah» f n) : ¬(100*f≤n) ↔ 60*f≤n ∧ n<100*f := by
  unfold ratio at *
  grind

theorem width (f n : Nat) (h : ratio «bar-pedaiah» f n) (x : n≤100*f) : (n-60*f)+(100*f-n)=40*f := by
  unfold ratio at *
  grind

end Talmud.FlavorRatios
