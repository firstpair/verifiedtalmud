import VerifiedTalmud.Catalog

namespace Talmud.PairedLiquids
open Catalog
set_option autoImplicit false

def analogy (p : Person) (w o u : Prop) := p=«rabbi-akiva» ∧ (w ∧ (u → o))

theorem unsupported (w u : Prop) : (analogy «rabbi-akiva» w False u) ↔ w ∧ ¬u := by
  unfold analogy at *
  grind

theorem test (w o : Prop) : (analogy «rabbi-akiva» w o False ∧ ¬ analogy «rabbi-akiva» w o True) ↔ w ∧ ¬o := by
  unfold analogy at *
  grind

end Talmud.PairedLiquids
