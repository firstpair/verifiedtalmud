import VerifiedTalmud.Catalog

namespace Talmud.ImpureMakeup
open Catalog
set_option autoImplicit false

def makeup (p : Person) (a b n k : Nat) := p=«rav-huna» ∧ (a=b ∧ a+b=n ∧ k=0)

theorem excluded (a b n k : Nat) (h : makeup «rav-huna» a b n k) (x : 0<n) : k<a ∧ a<n ∧ n=a+a := by
  unfold makeup at *
  grind

theorem contrast (a b n k : Nat) (h : makeup «rav-huna» a b n k) : (k=a ↔ n=0) ∧ (a-k)+(a-k)=n := by
  unfold makeup at *
  grind

end Talmud.ImpureMakeup
