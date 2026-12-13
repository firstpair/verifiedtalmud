import VerifiedTalmud.Catalog

namespace Talmud.SpokenAssent
open Catalog
set_option autoImplicit false

def passes (p : Person) (v : Prop) (n : Nat) := p=«rav-zera» ∧ ((v ∧ 1≤n) ∨ (¬v ∧ 3≤n))

theorem difference (n : Nat) : (passes «rav-zera» True n ∧ ¬ passes «rav-zera» False n) ↔ n=1 ∨ n=2 := by
  unfold passes at *
  grind

theorem equivalence (n : Nat) (h : 0<n) : ((passes «rav-zera» True n ↔ passes «rav-zera» False n) ↔ 3≤n) ∧ passes «rav-zera» False (n+2) := by
  unfold passes at *
  grind

end Talmud.SpokenAssent
