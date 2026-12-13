import VerifiedTalmud.Catalog

namespace Talmud.CombinedQuarter
open Catalog
set_option autoImplicit false

def combined (p : Person) (a b q : Nat) := p=«rabbi-akiva» ∧ (0<a ∧ 0<b ∧ a+b=q)

theorem neither (a b q : Nat) (x : combined «rabbi-akiva» a b q) : a<q ∧ b<q ∧ 2≤q := by
  unfold combined at *
  grind

theorem unique (a b q c : Nat) (x : combined «rabbi-akiva» a b q) (y : combined «rabbi-akiva» a c q) : b=c ∧ b=q-a := by
  unfold combined at *
  grind

end Talmud.CombinedQuarter
