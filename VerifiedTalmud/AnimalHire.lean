import VerifiedTalmud.Catalog

namespace Talmud.AnimalHire
open Catalog
set_option autoImplicit false

def scope (p : Person) (y c : Prop) := p=«rebbi-levi-from-sennabaris» ∧ (y ∧ c)

theorem season (y c : Prop) (h : scope «rebbi-levi-from-sennabaris» y c) : ¬scope «rebbi-levi-from-sennabaris» (¬y) c ∧ ¬scope «rebbi-levi-from-sennabaris» y (¬c) := by
  unfold scope at *
  grind

theorem carry (y c : Prop) (h : y ∨ c) : ¬scope «rebbi-levi-from-sennabaris» y c ↔ (y ↔ ¬c) := by
  unfold scope at *
  grind

end Talmud.AnimalHire
