import VerifiedTalmud.Catalog

namespace Talmud.PotVineAsymmetry
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 7:6:5.
MODELING: Compare only the two stated arrangements of unperforated pots. The five-pot case is disputed between Eleazar and Yohanan without assigning directions. Count contacts by distinct pot and vine pairs. -/

def disputed (p : Person) (pots : Nat) (vines : Nat) := p=«rabbi-yochanan-b-napacha» ∧ pots=5 ∧ vines=1

def agreed (pots : Nat) (vines : Nat) := pots=1 ∧ vines=5

theorem countingPairsLosesInformation (pots : Nat) (vines : Nat) : (disputed «rabbi-yochanan-b-napacha» pots vines ∨ agreed pots vines) → pots*vines=5 := by
  unfold disputed agreed at *
  grind

theorem asymmetryIdentifiesDispute (pots : Nat) (vines : Nat) : (disputed «rabbi-yochanan-b-napacha» pots vines ∨ agreed pots vines) → (disputed «rabbi-yochanan-b-napacha» pots vines ↔ vines<pots) := by
  unfold disputed agreed at *
  grind

end Talmud.PotVineAsymmetry
