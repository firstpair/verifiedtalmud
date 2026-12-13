import VerifiedTalmud.Catalog
/-! Taanit 23a:14–17. SOURCE: seventy years for fruit and seventy years
of sleep. MODEL: align planting and the start of sleep to the same year.
Harvest is possible from year seventy. The narrative supplies the exact
duration independently of the sight of fruit. -/
namespace Talmud.CarobYears
open Catalog

def possibleHarvest (start wake : Nat) := start + 70 ≤ wake
def reportedSleep (p : Person) (start wake : Nat) := p = «choni-hameagel1» ∧ wake = start + 70

theorem sufficient (a b : Nat) (h : reportedSleep «choni-hameagel1» a b) : possibleHarvest a b :=
  Nat.le_of_eq h.2.symm

theorem earliest (a b : Nat) (h : reportedSleep «choni-hameagel1» a b) (k : Nat) :
    possibleHarvest a k ↔ b ≤ k := by rw [h.2]; rfl

theorem underdetermined (a : Nat) :
    possibleHarvest a (a+71) ∧ ¬reportedSleep «choni-hameagel1» a (a+71) := by
  simp [reportedSleep,possibleHarvest]

theorem offsets (a b d : Nat) (h : reportedSleep «choni-hameagel1» a b) :
    possibleHarvest (a+d) b ↔ d = 0 := by
  rw [h.2]
  unfold possibleHarvest
  omega

end Talmud.CarobYears
