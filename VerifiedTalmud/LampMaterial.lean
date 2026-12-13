import VerifiedTalmud.Catalog

namespace Talmud.LampMaterial
open Catalog
set_option autoImplicit false

def eligible (p : Person) (i l h : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ ((i ↔ h) ∧ (i → l))

theorem inside (l h : Prop) : eligible «rabbi-shmuel-b-yitzhak» True l h ↔ h ∧ l := by
  unfold eligible at *
  grind

theorem separate (i l h : Prop) (x : eligible «rabbi-shmuel-b-yitzhak» i l h) (y : ¬l) : ¬i ∧ ¬h := by
  unfold eligible at *
  grind

end Talmud.LampMaterial
