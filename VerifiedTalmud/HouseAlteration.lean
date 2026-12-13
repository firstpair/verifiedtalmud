import VerifiedTalmud.Catalog

namespace Talmud.HouseAlteration
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 8:7:1–2.
MODELING: Judah distinguishes rebuilding on the old site with substantial changes from mere refinishing. Test the stated reductions and division into two, with other changes absent. -/

def houseAlteration (p : Person) (oldSize : Nat) (newSize : Nat) (houses : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (newSize<oldSize ∨ houses=2)

theorem criterion (oldSize : Nat) (newSize : Nat) (houses : Nat) (h : houses=1) : houseAlteration «rabbi-yehudah-b-ilai» oldSize newSize houses ↔ newSize<oldSize := by
  unfold houseAlteration at *
  grind

theorem consequence (oldSize : Nat) (newSize : Nat) : houseAlteration «rabbi-yehudah-b-ilai» oldSize newSize 2 ∧ ¬houseAlteration «rabbi-yehudah-b-ilai» oldSize newSize 1 ↔ oldSize≤newSize := by
  unfold houseAlteration at *
  grind

end Talmud.HouseAlteration
