import VerifiedTalmud.Catalog

namespace Talmud.SowingSpecificity
open Catalog
set_option autoImplicit false

def categories (p : Person) (g q : Prop) (n : Nat) := p=«rav-zera» ∧ (g ∧ (q → n=2) ∧ (¬q → n=1))

theorem reversal (g q : Prop) (n : Nat) (x : categories «rav-zera» g q n) : (q ↔ n=2) ∧ (n=1 ↔ ¬q) := by
  unfold categories at *
  grind

theorem shared (g q : Prop) (n : Nat) (x : categories «rav-zera» g q n) : categories «rav-zera» g (¬q) (3-n) ∧ n≠3-n := by
  unfold categories at *
  grind

end Talmud.SowingSpecificity
