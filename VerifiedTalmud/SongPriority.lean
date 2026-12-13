import VerifiedTalmud.Catalog

namespace Talmud.SongPriority
open Catalog
set_option autoImplicit false

def transfer (p : Person) (n f s : Prop) := p=«rabbi-yirmeyah» ∧ (n ∧ f ∧ ¬s)

theorem exception (n f : Prop) : (transfer «rabbi-yirmeyah» n f False ∧ ¬ transfer «rabbi-yirmeyah» n f True) ↔ n ∧ f := by
  unfold transfer at *
  grind

theorem disjoint (n f s : Prop) (x : n) (h : ¬transfer «rabbi-yirmeyah» n f s) : ¬f ∨ s := by
  unfold transfer at *
  grind

end Talmud.SongPriority
