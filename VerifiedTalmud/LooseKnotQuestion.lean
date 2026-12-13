import VerifiedTalmud.Catalog

namespace Talmud.LooseKnotQuestion
open Catalog
set_option autoImplicit false

def concern (p : Person) (a l c : Prop) := p=«rav-yosef-b-chiyya» ∧ ((a ∨ l) ∧ c)

theorem residual (l c : Prop) : (concern «rav-yosef-b-chiyya» False l c ↔ l ∧ c) ∧ (¬c → ¬ concern «rav-yosef-b-chiyya» True l c) := by
  unfold concern at *
  grind

theorem pull (a l c : Prop) : (concern «rav-yosef-b-chiyya» a l c ∧ ¬ concern «rav-yosef-b-chiyya» False l c) ↔ a ∧ ¬l ∧ c := by
  unfold concern at *
  grind

end Talmud.LooseKnotQuestion
