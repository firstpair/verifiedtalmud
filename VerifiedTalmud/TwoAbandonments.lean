import VerifiedTalmud.Catalog

namespace Talmud.TwoAbandonments
open Catalog
set_option autoImplicit false

def permit (p : Person) (a : Prop) := p=«joshua» ∧ a ∨ p=«king-david» ∧ ¬a

theorem opposite (a : Prop) : (permit «joshua» a ↔ ¬permit «king-david» a) ∧ (permit «joshua» a ↔ permit «king-david» (¬a)) := by
  have distinct : «joshua» ≠ «king-david» := by decide
  unfold permit at *
  grind

theorem infer (p : Person) (a : Prop) (h : permit p a) : (p=«joshua» ↔ a) ∧ (p=«king-david» ↔ ¬a) := by
  have distinct : «joshua» ≠ «king-david» := by decide
  unfold permit at *
  grind

end Talmud.TwoAbandonments
