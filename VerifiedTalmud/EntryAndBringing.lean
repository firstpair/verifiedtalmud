import VerifiedTalmud.Catalog

namespace Talmud.EntryAndBringing
open Catalog
set_option autoImplicit false

def scope (p : Person) (i u o b : Prop) := p=«rabbi-akiva» ∧ ((i ∨ u → ¬o) ∧ (o ↔ b))

theorem extension (i u o b : Prop) (h : scope «rabbi-akiva» i u o b) (k : i ∨ u) : ¬b ∧ ¬o := by
  unfold scope at *
  grind

theorem needed (i u : Prop) : (scope «rabbi-akiva» i False True True ∧ ¬ scope «rabbi-akiva» i u True True) ↔ u ∧ ¬i := by
  unfold scope at *
  grind

end Talmud.EntryAndBringing
