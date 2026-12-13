import VerifiedTalmud.Catalog

namespace Talmud.ChangedInclination
open Catalog
set_option autoImplicit false

def responses (p : Person) (t s : Prop) := p=«abraham» ∧ t ∧ ¬s ∨ p=«king-david» ∧ ¬t ∧ s

theorem contrast (t s u v : Prop) (a : responses «abraham» t s) (d : responses «king-david» u v) : (t ↔ ¬u) ∧ (s ↔ ¬v) := by
  have distinct : «abraham» ≠ «king-david» := by decide
  unfold responses at *
  grind

theorem common (t s : Prop) (x : responses «abraham» t s ∨ responses «king-david» t s) : (t ∨ s) ∧ ¬(t ∧ s) := by
  have distinct : «abraham» ≠ «king-david» := by decide
  unfold responses at *
  grind

end Talmud.ChangedInclination
