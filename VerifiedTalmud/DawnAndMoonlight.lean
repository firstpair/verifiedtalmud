import VerifiedTalmud.Catalog

namespace Talmud.DawnAndMoonlight
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 3:2:1–2.
MODELING: Test the proposed visual distinction at the end of the month only. Within the two stated sources of illumination, a moonbeam does not spread across the entire east. -/

def observed (illumination : Prop) (spread : Prop) (moon : Prop) := illumination ∧ (spread ↔ ¬moon)

def simpleTest (illumination : Prop) := illumination

def refined (illumination : Prop) (spread : Prop) := illumination ∧ spread

theorem removingTheFalsePositive (illumination : Prop) (spread : Prop) (moon : Prop) : observed illumination spread moon → (simpleTest illumination ∧ ¬refined illumination spread ↔ moon) := by
  unfold observed simpleTest refined at *
  grind

theorem recoveringSource (illumination : Prop) (spread : Prop) (moon : Prop) : observed illumination spread moon → ∀ s m, observed illumination s m → ((spread ↔ s) ↔ (moon ↔ m)) := by
  unfold observed at *
  grind

end Talmud.DawnAndMoonlight
