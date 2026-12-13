import VerifiedTalmud.Catalog

namespace Talmud.RecordedFailing
open Catalog
set_option autoImplicit false

def wishes (p : Person) (w : Prop) := p=«moses» ∧ w ∨ p=«king-david» ∧ ¬w

theorem common (w : Prop) : ¬(wishes «moses» w ∧ wishes «king-david» w) ∧ (wishes «moses» w ∨ wishes «king-david» w) := by
  have distinct : «moses» ≠ «king-david» := by decide
  unfold wishes at *
  grind

theorem personal (m d : Prop) (x : wishes «moses» m) (y : wishes «king-david» d) : ¬(m ↔ d) ∧ (m → ¬d) := by
  have distinct : «moses» ≠ «king-david» := by decide
  unfold wishes at *
  grind

end Talmud.RecordedFailing
