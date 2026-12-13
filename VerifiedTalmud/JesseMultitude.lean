import VerifiedTalmud.Catalog

namespace Talmud.JesseMultitude
open Catalog
set_option autoImplicit false

def crowds (p : Person) (o i t : Nat) := p=«jesse» ∧ (600000≤o ∧ 600000≤i ∧ 600000≤t)

theorem total (o i t : Nat) (h : crowds «jesse» o i t) : 1800000≤o+i+t ∧ (o+i+t=1800000 → o=i ∧ i=t) := by
  unfold crowds at *
  grind

theorem reuse (n : Nat) : (crowds «jesse» n n n ∧ n<1800000) ↔ 600000≤n ∧ n<1800000 := by
  unfold crowds at *
  grind

end Talmud.JesseMultitude
