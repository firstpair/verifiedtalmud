import VerifiedTalmud.Catalog

namespace Talmud.MountainAdornment
open Catalog
set_option autoImplicit false

def object (p : Person) (m h w : Prop) := p=«rabbi-yose-hagelili» ∧ ((m → ¬w) ∧ (h → w))

theorem exclude (m h w : Prop) (x : object «rabbi-yose-hagelili» m h w) : ¬(m ∧ h) ∧ (h → ¬m) := by
  unfold object at *
  grind

theorem site (m h : Prop) : (object «rabbi-yose-hagelili» m h True ∧ object «rabbi-yose-hagelili» m h False) ↔ ¬m ∧ ¬h := by
  unfold object at *
  grind

end Talmud.MountainAdornment
