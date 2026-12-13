import VerifiedTalmud.Catalog

namespace Talmud.CoalIgnition
open Catalog
set_option autoImplicit false

def contrast (p : Person) (n t : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<t ∧ t≤n)

theorem gap (n t : Nat) (h : contrast «rabbi-yehudah-b-ilai» n t) : (¬(n<2*t) ↔ t≤n-t) := by
  unfold contrast at *
  grind

theorem smallest (n : Nat) : (∃ t, contrast «rabbi-yehudah-b-ilai» n t ∧ 2*t≤n) ↔ 2≤n := by
  unfold contrast
  constructor
  · grind
  · intro h
    exact ⟨1, by grind⟩

end Talmud.CoalIgnition
