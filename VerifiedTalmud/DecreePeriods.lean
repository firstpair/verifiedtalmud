import VerifiedTalmud.Catalog

namespace Talmud.DecreePeriods
open Catalog
set_option autoImplicit false

def decree (p : Person) (g t : Prop) := p=«moses» ∧ g ∨ p=«joshua» ∧ t ∨ p=«king-david»

theorem residual (g t : Prop) : (decree «king-david» g t ∧ ¬decree «moses» g t ∧ ¬decree «joshua» g t) ↔ ¬g ∧ ¬t := by
  have a : «moses» ≠ «joshua» := by decide
  have b : «moses» ≠ «king-david» := by decide
  have c : «joshua» ≠ «king-david» := by decide
  unfold decree at *
  grind

theorem earlier (g t : Prop) : (decree «moses» g t ∨ decree «joshua» g t) ↔ (decree «king-david» g t ∧ (g ∨ t)) := by
  have a : «moses» ≠ «joshua» := by decide
  have b : «moses» ≠ «king-david» := by decide
  have c : «joshua» ≠ «king-david» := by decide
  unfold decree at *
  grind

end Talmud.DecreePeriods
