import VerifiedTalmud.Catalog

namespace Talmud.OpposedCentres
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 5:6:1–2.
MODELING: Bar Kappara’s difficulty concerns opposing centres. Use the Mishnah’s isolated home branch, measuring distance to each in cubits. No decision on overlaps. -/

def homeOnly (p : Person) (house : Nat) (deposit : Nat) := p=«bar-kappara» ∧ (house≤2000 ∧ 2000<deposit)

theorem criterion (house : Nat) (deposit : Nat) (h : homeOnly «bar-kappara» house deposit) : house<deposit := by
  unfold homeOnly at *
  grind

theorem consequence (house : Nat) (deposit : Nat) (h : deposit=house+1) : homeOnly «bar-kappara» house deposit ↔ house=2000 := by
  unfold homeOnly at *
  grind

end Talmud.OpposedCentres
