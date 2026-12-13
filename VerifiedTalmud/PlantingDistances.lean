import VerifiedTalmud.Catalog

namespace Talmud.PlantingDistances
open Catalog

/- SOURCE: Bava Batra 26a:7–10.
MODELING: Model Shmuel's ordinary spacing in two regions in common units. For Rav Yosef's tree-to-vine case take an unspecified positive addition to the local baseline. -/

def babylon (p : Person) (unitSize : Nat) (gap : Nat) := p=«shmuel-(amora)» ∧ 2*unitSize≤gap

def israel (p : Person) (unitSize : Nat) (gap : Nat) := p=«shmuel-(amora)» ∧ 4*unitSize≤gap

def mixed (p : Person) (unitSize : Nat) (gap : Nat) (extra : Nat) := p=«rav-yosef-b-chiyya» ∧ 2*unitSize+extra≤gap

theorem regionalGap (unitSize : Nat) (gap : Nat) : babylon «shmuel-(amora)» unitSize gap ∧ ¬israel «shmuel-(amora)» unitSize gap ↔ 2*unitSize≤gap ∧ gap<4*unitSize := by
  unfold babylon israel at *
  grind

theorem mixedPlantingSensitivity (unitSize : Nat) (gap : Nat) (extra : Nat) : gap=4*unitSize → (mixed «rav-yosef-b-chiyya» unitSize gap extra ↔ extra≤2*unitSize) := by
  unfold mixed at *
  grind

end Talmud.PlantingDistances
