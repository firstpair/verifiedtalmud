import VerifiedTalmud.Catalog

namespace Talmud.VisibleWalls
open Catalog
set_option autoImplicit false

def allowed (s h v w c : Prop) := ((h ∧ c) ∨ (¬h ∧ ((s ∧ v) ∨ (¬s ∧ w))))

theorem separate (h v w c : Prop) : (¬(allowed True h v w c ↔ allowed False h v w c)) ↔ ¬h ∧ (v ↔ ¬w) := by
  unfold allowed at *
  grind

theorem inner (s v c : Prop) : (allowed s True v False c ↔ allowed (¬s) True False v c) ∧ (allowed s True v False c ↔ c) := by
  unfold allowed at *
  grind

end Talmud.VisibleWalls
