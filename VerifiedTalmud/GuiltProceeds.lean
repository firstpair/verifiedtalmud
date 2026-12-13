import VerifiedTalmud.Catalog

namespace Talmud.GuiltProceeds
open Catalog
set_option autoImplicit false

def individual (i h r c : Prop) := ((h ↔ i) ∧ (r ↔ i ∧ c))

theorem diagnosis (i h r c : Prop) (x : individual i h r c) : (r → h) ∧ (h ∧ ¬r ↔ i ∧ ¬c) := by
  unfold individual at *
  grind

theorem joint (h r c : Prop) : (individual True h r c ∨ individual False h r c) ↔ (r ↔ h ∧ c) := by
  unfold individual at *
  grind

end Talmud.GuiltProceeds
