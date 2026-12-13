import VerifiedTalmud.Catalog

namespace Talmud.TempleBenediction
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 7:1:6.
MODELING: Hold the seven topics other than the Temple fixed. Count Idi’s wording either as a substitution or as an extra blessing to test the stated total. -/

def tally (choices : Nat) (others : Nat) (total : Nat) := others=7 ∧ total=choices+others

theorem uniqueSlot (choices : Nat) (others : Nat) (total : Nat) : tally choices others total → (total=8 ↔ choices=1) := by
  unfold tally at *
  grind

theorem doubleCounting (choices : Nat) (others : Nat) (total : Nat) : tally choices others total → choices=2 → total-8=1 := by
  unfold tally at *
  grind

end Talmud.TempleBenediction
