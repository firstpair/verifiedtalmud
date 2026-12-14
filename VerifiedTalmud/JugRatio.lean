import VerifiedTalmud.Catalog

namespace Talmud.JugRatio
open Catalog
set_option autoImplicit false

def ratio (p : Person) (l w : Nat) := p=«rav-chisda» ∧ (w=l)

theorem remainder (l w a b : Nat) (x : ratio «rav-chisda» l w) (y : ratio «rav-chisda» a b) (k : a≤l) : ratio «rav-chisda» (l-a) (w-b) ∧ b≤w := by
  unfold ratio at *
  grind

theorem offset (l a b w : Nat) (x : ratio «rav-chisda» (l+a) (w+b)) (h : w<l) : a<b ∧ l-w=b-a := by
  unfold ratio at *
  grind

end Talmud.JugRatio
