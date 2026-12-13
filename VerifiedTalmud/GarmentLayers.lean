import VerifiedTalmud.Catalog

namespace Talmud.GarmentLayers
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:8:5.
MODELING: Compare the woman’s single outer garment with Simeon son of Eleazar’s inner-first sequence. Count only the garments in that sequence. -/

def sequence (p : Person) (layers : Nat) (remaining : Nat) (torn : Nat) := p=«rabbi-shimon-b-elazar» ∧ layers=1+remaining ∧ torn=1+remaining

def outer (torn : Nat) := torn=1

theorem convergence (layers : Nat) (remaining : Nat) (torn : Nat) : sequence «rabbi-shimon-b-elazar» layers remaining torn → (outer torn ↔ layers=1) := by
  unfold sequence outer at *
  grind

theorem tenLayers (layers : Nat) (remaining : Nat) (torn : Nat) : sequence «rabbi-shimon-b-elazar» layers remaining torn → layers=10 → torn-1=9 ∧ ¬outer torn := by
  unfold sequence outer at *
  grind

end Talmud.GarmentLayers
