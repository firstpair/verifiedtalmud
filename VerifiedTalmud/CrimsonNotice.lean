import VerifiedTalmud.Catalog

namespace Talmud.CrimsonNotice
open Catalog
set_option autoImplicit false

def sign (p : Person) (r w k : Prop) := p=«rabbi-elazar-hakappar» ∧ ((r → w) ∧ (w → k))

theorem withoutNotice (r w k : Prop) (x : sign «rabbi-elazar-hakappar» r w k) (h : ¬k) : ¬w ∧ ¬r := by
  unfold sign at *
  grind

theorem incomplete (r k : Prop) : sign «rabbi-elazar-hakappar» r False k ↔ ¬r := by
  unfold sign at *
  grind

end Talmud.CrimsonNotice
