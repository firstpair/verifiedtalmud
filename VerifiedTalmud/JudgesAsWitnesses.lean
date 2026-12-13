import VerifiedTalmud.Catalog

namespace Talmud.JudgesAsWitnesses
open Catalog
set_option autoImplicit false

def allocation (p : Person) (n w : Nat) := p=«rav-zera» ∧ (w=2 ∨ w=n)

theorem remainder (n w : Nat) (h : allocation «rav-zera» n w) (k : 2<n) : (n-w=0 ↔ w=n) ∧ (0<n-w ↔ w=2) := by
  unfold allocation at *
  grind

theorem capacity (n q : Nat) (k : 2<n) (a : 0<q) : (∃ w : Nat, allocation «rav-zera» n w ∧ q≤n-w) ↔ q+2≤n := by
  unfold allocation at *
  constructor
  · grind
  · intro hyp
    exact ⟨2, by grind⟩

end Talmud.JudgesAsWitnesses
