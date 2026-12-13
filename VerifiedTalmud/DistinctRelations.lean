import VerifiedTalmud.Catalog

namespace Talmud.DistinctRelations
open Catalog
set_option autoImplicit false

def analogy (p : Person) (w a v : Prop) := p=«rabbi-haggai» ∧ ((w → ¬a) ∧ (v → w ∧ a))

theorem blocked (w a v : Prop) (x : analogy «rabbi-haggai» w a v) : ¬v ∧ (a → ¬w) := by
  unfold analogy at *
  grind

theorem limits (w a : Prop) : (analogy «rabbi-haggai» w a False ∧ ¬analogy «rabbi-haggai» w a True) ↔ ¬(w ∧ a) := by
  unfold analogy at *
  grind

end Talmud.DistinctRelations
