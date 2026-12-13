import VerifiedTalmud.Catalog

namespace Talmud.DefeatedAnalogy
open Catalog
set_option autoImplicit false

def transfer (p : Person) (i a h : Prop) := p=«rabbi-yirmeyah» ∧ (i ∧ ¬a ∧ ¬h)

theorem defeat (i h : Prop) (x : i) : ¬ transfer «rabbi-yirmeyah» i True h ∧ (transfer «rabbi-yirmeyah» i False h ↔ ¬h) := by
  unfold transfer at *
  grind

theorem repair (i a h : Prop) (x : ¬ transfer «rabbi-yirmeyah» i a h) (y : transfer «rabbi-yirmeyah» i False h) : a ∧ i ∧ ¬h ∧ ¬ transfer «rabbi-yirmeyah» i a False := by
  unfold transfer at *
  grind

end Talmud.DefeatedAnalogy
