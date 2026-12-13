import VerifiedTalmud.Catalog

namespace Talmud.CubitsAndWalls
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 1:1:8.
MODELING: Read the opening criteria as lower bounds. Do not transfer them to the separate mezuzah discussion. -/

def dimension (p : Person) (width : Nat) := p=rabi ∧ 4≤width

def enclosure (p : Person) (walls : Nat) := p=«shimon-bar-yochai» ∧ 4≤walls

def joint (p : Person) (width : Nat) (walls : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 4≤width ∧ 4≤walls

theorem intersection (width : Nat) (walls : Nat) : joint «rabbi-yehudah-b-ilai» width walls ↔ dimension rabi width ∧ enclosure «shimon-bar-yochai» walls := by
  unfold dimension enclosure joint at *
  grind

theorem effectOfAnExtraWall (width : Nat) (walls : Nat) : ¬joint «rabbi-yehudah-b-ilai» width walls ∧ joint «rabbi-yehudah-b-ilai» width (walls+1) ↔ dimension rabi width ∧ walls=3 := by
  unfold dimension joint at *
  grind

end Talmud.CubitsAndWalls
