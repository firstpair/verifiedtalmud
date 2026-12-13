import VerifiedTalmud.Catalog

namespace Talmud.DaylightBeams
open Catalog
set_option autoImplicit false

/- An illustrative score counts extra people and torches against
   a possible visibility penalty for daylight. -/
def quieter (owner : Person) (base extra torches daylight : Nat) :=
  owner = «rav-yosef-b-chiyya» ∧ base + daylight < base + extra + torches

theorem criterion (b e t d : Nat) :
    quieter «rav-yosef-b-chiyya» b e t d ↔ d < e+t := by
  simp [quieter]
  omega

theorem robust (b e t budget : Nat) :
    (∀ d, d≤budget → quieter «rav-yosef-b-chiyya» b e t d) ↔ budget<e+t := by
  constructor
  · intro h; exact (criterion ..).mp (h budget (Nat.le_refl _))
  · intro h d hd; rw [criterion]; omega

end Talmud.DaylightBeams
