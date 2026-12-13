import VerifiedTalmud.Catalog

namespace Talmud.CanopyMajority
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 20:1:3.
MODELING: Model Judah ben Pazi's reported prior majority in a uniform-width canopy measured by whole cubits. Distinguish four cubits in the incident from a universal threshold. -/

def majority (p : Person) (spread : Nat) (total : Nat) := p=«rabbi-yehudah-b-pazi» ∧ spread≤total ∧ 2*spread>total

theorem fourCubitLimit (total : Nat) : 4≤total → (majority «rabbi-yehudah-b-pazi» 4 total ↔ total<8) := by
  unfold majority at *
  grind

theorem firstQualifyingExtension (spread : Nat) (total : Nat) : spread<total → (¬majority «rabbi-yehudah-b-pazi» spread total ∧ majority «rabbi-yehudah-b-pazi» (spread+1) total ↔ total=2*spread ∨ total=2*spread+1) := by
  unfold majority at *
  grind

end Talmud.CanopyMajority
