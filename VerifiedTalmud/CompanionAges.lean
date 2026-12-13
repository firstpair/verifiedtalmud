import VerifiedTalmud.Catalog

namespace Talmud.CompanionAges
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:2:5.
MODELING: The childhood recollection and later walk with Rabbi provide two lower bounds. Do not choose a generation for Eleazar son of Zadok. -/

def record (p : Person) (early : Nat) (later : Nat) (gap : Nat) := p=rabi ∧ 10≤early ∧ 30≤later ∧ later=early+gap

theorem conditionalInterval (early : Nat) (later : Nat) (gap : Nat) : record rabi early later gap → early=10 → 20≤gap := by
  unfold record at *
  grind

theorem boundsAlone  : record rabi 11 30 19 ∧ ¬record rabi 10 29 19 := by
  unfold record at *
  grind

end Talmud.CompanionAges
