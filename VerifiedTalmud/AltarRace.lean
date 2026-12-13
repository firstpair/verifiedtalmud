import VerifiedTalmud.Catalog

namespace Talmud.AltarRace
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:1:14.
MODELING: Hiyya’s four-cubit rule as reported. First and second are times entering the altar zone. Approach times refer to a separate earlier ramp mark. Leave ties undecided. -/

def winner (p : Person) (first : Nat) (second : Nat) := p=«rabbi-chiyya» ∧ first<second

def early (approachA : Nat) (approachB : Nat) := approachA<approachB

theorem overtaking (first : Nat) (second : Nat) (approachA : Nat) (approachB : Nat) : early approachA approachB → first≠second → (¬winner «rabbi-chiyya» first second ↔ second<first) := by
  unfold winner early at *
  grind

theorem equalTravel (first : Nat) (second : Nat) (approachA : Nat) (approachB : Nat) (span : Nat) : first=approachA+span → second=approachB+span → (winner «rabbi-chiyya» first second ↔ early approachA approachB) := by
  unfold winner early at *
  grind

end Talmud.AltarRace
