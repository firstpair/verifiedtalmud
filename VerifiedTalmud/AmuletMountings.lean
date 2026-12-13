import VerifiedTalmud.Catalog

namespace Talmud.AmuletMountings
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:2:13.
MODELING: Use only the stated conditions repeated in the reply to the tube question. The unqualified Yonatan name identifies the local report. Do not decide whether a tube belongs to either excluded class. -/

def base (proven : Prop) (written : Prop) (herbal : Prop) := proven ∧ (written ∨ herbal)

def mounted (p : Person) (proven : Prop) (written : Prop) (herbal : Prop) (bracelet : Prop) (ring : Prop) := p=«rabbi-yonatan» ∧ proven ∧ (written ∨ herbal) ∧ ¬bracelet ∧ ¬ring

theorem groundOfRejection (proven : Prop) (written : Prop) (herbal : Prop) (bracelet : Prop) (ring : Prop) : base proven written herbal → (¬mounted «rabbi-yonatan» proven written herbal bracelet ring ↔ bracelet ∨ ring) := by
  unfold base mounted at *
  grind

theorem removingOneObstacle (proven : Prop) (written : Prop) (herbal : Prop) (bracelet : Prop) : mounted «rabbi-yonatan» proven written herbal bracelet False ∧ ¬mounted «rabbi-yonatan» proven written herbal bracelet True ↔ base proven written herbal ∧ ¬bracelet := by
  unfold base mounted at *
  grind

end Talmud.AmuletMountings
