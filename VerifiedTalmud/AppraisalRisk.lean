import VerifiedTalmud.Catalog

namespace Talmud.AppraisalRisk
open Catalog
set_option autoImplicit false

def gain (p : Person) (g d n : Nat) := p=«rav-assi» ∧ (g=30*d+n)

theorem offset (g d n : Nat) (h : gain «rav-assi» g d n) : g>30*d ↔ 0<n := by
  unfold gain at *
  grind

theorem inadequate (g d : Nat) (x : g<30*d) : ¬∃ n, gain «rav-assi» g d n := by
  rintro ⟨n,h⟩
  have := h.2
  omega

end Talmud.AppraisalRisk
