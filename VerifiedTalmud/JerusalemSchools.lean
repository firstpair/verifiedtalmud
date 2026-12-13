import VerifiedTalmud.Catalog

namespace Talmud.JerusalemSchools
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:1:2.
MODELING: Phinehas reports 460 synagogues in Hebrew. Count one Scripture and one Mishnah provision per synagogue, not separate buildings or judicial appointments. -/

def facilities (p : Person) (synagogues : Nat) (schools : Nat) (studyHouses : Nat) := p=«rabbi-pinchas» ∧ schools=synagogues ∧ studyHouses=synagogues

theorem reportedCapacity (schools : Nat) (studyHouses : Nat) : facilities «rabbi-pinchas» 460 schools studyHouses → schools+studyHouses=920 := by
  unfold facilities at *
  grind

theorem translationEffect (schools : Nat) (studyHouses : Nat) : facilities «rabbi-pinchas» 469 schools studyHouses → schools+studyHouses=920+18 := by
  unfold facilities at *
  grind

end Talmud.JerusalemSchools
