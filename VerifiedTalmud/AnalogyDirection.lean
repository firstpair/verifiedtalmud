import VerifiedTalmud.Catalog

namespace Talmud.AnalogyDirection
open Catalog
set_option autoImplicit false

def comparison (p : Person) (a d r : Prop) := p=«rav-zera» ∧ ((a → r) ∧ (d → ¬r))

theorem incompatible (a d r : Prop) (h : comparison «rav-zera» a d r) : ¬(a ∧ d) ∧ (a ∨ d → (a ↔ r)) := by
  unfold comparison at *
  grind

theorem ambiguous (r : Prop) : (∃ a d, comparison «rav-zera» a d r ∧ (a ∨ d)) ∧ ¬(comparison «rav-zera» True False r ∧ comparison «rav-zera» False True r) := by
  unfold comparison at *
  exact ⟨⟨r,¬r,by grind⟩,by grind⟩

end Talmud.AnalogyDirection
