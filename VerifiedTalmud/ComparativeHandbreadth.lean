import VerifiedTalmud.Catalog

namespace Talmud.ComparativeHandbreadth
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n b u : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (0<u ∧ b+u≤n)

theorem invariance (n b u d : Nat) : (threshold «rabbi-yehoshua-b-levi» n b u ↔ threshold «rabbi-yehoshua-b-levi» (n+d) (b+d) u) := by
  unfold threshold at *
  grind

theorem interval (n b c u : Nat) (h : threshold «rabbi-yehoshua-b-levi» n b u) (k : ¬threshold «rabbi-yehoshua-b-levi» n c u) : b<c ∧ b≤n-u ∧ n-u<c := by
  unfold threshold at *
  grind

end Talmud.ComparativeHandbreadth
