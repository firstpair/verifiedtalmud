import VerifiedTalmud.Catalog

namespace Talmud.ImportedSanctuaryDust
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:2:10.
MODELING: Compare the initial demand for digging with the reply that dust may be brought and placed on the floor. Model dust already there or subsequently placed and assume dug dust is on the floor. -/

def sourceTest (onFloor : Prop) (placed : Prop) := onFloor ∨ placed

def digTest (dug : Prop) := dug

theorem newlyPlacedDust (onFloor : Prop) (placed : Prop) (dug : Prop) : ¬onFloor → ¬dug → (sourceTest onFloor placed ∧ ¬digTest dug ↔ placed) := by
  unfold sourceTest digTest at *
  grind

theorem noReverseImplication (onFloor : Prop) (placed : Prop) (dug : Prop) : (dug → onFloor) → (digTest dug → sourceTest onFloor placed) ∧ sourceTest False True ∧ ¬digTest False := by
  unfold sourceTest digTest at *
  grind

end Talmud.ImportedSanctuaryDust
