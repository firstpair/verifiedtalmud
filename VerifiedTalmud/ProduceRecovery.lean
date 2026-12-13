import VerifiedTalmud.Catalog

namespace Talmud.ProduceRecovery
open Catalog
set_option autoImplicit false

def allocation (p : Person) (q f u s : Nat) := p=«rava» ∧ f≤u ∧ q+f≤u+s

theorem remaining (p f u s : Nat) (h : f≤u) : allocation «rava» p f u s ↔ p≤u-f+s := by
  unfold allocation at *
  grind

theorem shortage (p f u s : Nat) (h : f≤u) : allocation «rava» p f u s ↔ p+f-u≤s := by
  unfold allocation at *
  grind

end Talmud.ProduceRecovery
