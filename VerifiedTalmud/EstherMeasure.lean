import VerifiedTalmud.Catalog
/-! 15b:9–10. Preserve the variants as a set of final lengths in cubits. Compare all with Jeremiah’s two-cubit starting point, without assigning the anonymous versions to him. -/
namespace Talmud.EstherMeasure
open Catalog

def reported (p : Person) (n : Nat) := p = «esther» ∧ n ∈ [12,16,24,60,200]
theorem bounds (n : Nat) (h : reported «esther» n) : 10 ≤ n-2 ∧ n-2 ≤ 198 := by
  have := h.2; simp at this; omega
theorem large (n : Nat) (h : reported «esther» n) : 60 < n ↔ n = 200 := by
  have := h.2; simp at this; omega
theorem factors (f : Nat) : reported «esther» (2*f) ↔ f ∈ [6,8,12,30,100] := by
  simp [reported]; omega
theorem injective (m n : Nat) (x : reported «esther» m) (y : reported «esther» n) :
    m-2 = n-2 ↔ m = n := by
  have := bounds _ x; have := bounds _ y; omega

end Talmud.EstherMeasure
