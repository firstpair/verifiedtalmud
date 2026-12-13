import VerifiedTalmud.Catalog

namespace Talmud.EstherWriting
open Catalog
set_option autoImplicit false

def esther (p : Person) (r w h : Prop) := p=«shmuel-(amora)» ∧ (r ∧ ¬w ∧ ¬h)

theorem inspiration (r w h : Prop) (x : esther «shmuel-(amora)» r w h) : ¬(r → w) ∧ ¬(r → h) := by
  unfold esther at *
  grind

theorem classification (r w h : Prop) (x : esther «shmuel-(amora)» r w h) : (w ↔ h) ∧ ¬(¬h → ¬r) := by
  unfold esther at *
  grind

end Talmud.EstherWriting
