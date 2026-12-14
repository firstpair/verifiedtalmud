import VerifiedTalmud.Catalog

namespace Talmud.GrapeHarvestImpurity
open Catalog
set_option autoImplicit false

def premise (p : Person) (r b u : Prop) := p=«rabbi-yonah» ∧ (r ∧ (r → u) ∧ (¬b → u))

theorem compatible (r b u : Prop) (x : premise «rabbi-yonah» r b u) : premise «rabbi-yonah» r False u ∧ premise «rabbi-yonah» r True u := by
  unfold premise at *
  grind

theorem inference (r b u : Prop) (x : premise «rabbi-yonah» r b u) (h : ¬b) : u ∧ ¬(u → b) ∧ ¬(r → b) := by
  unfold premise at *
  grind

end Talmud.GrapeHarvestImpurity
