import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 29b:28. Rabba and Rav Yosef on weekday New Moon of Tevet, with the three-and-one alternatives in :25.
MODEL: An integral count of comparable weekday occasions. Count assignments to the New Moon reading.
-/
namespace Talmud.TevetReaders
open Catalog

def lunar (v : Person) (n : Nat) :=
  if v=«rabbah-b-nachmani» then 3*n else if v=«rav-yosef-b-chiyya» then n else 0

theorem gap (n : Nat) :
    lunar «rabbah-b-nachmani» n - lunar «rav-yosef-b-chiyya» n = 2*n := by
  simp [lunar,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»]; omega

theorem recover (n x y : Nat) (h : x≤n) (k : y≤n) :
    (lunar «rabbah-b-nachmani» x + lunar «rav-yosef-b-chiyya» (n-x) = lunar «rabbah-b-nachmani» y + lunar «rav-yosef-b-chiyya» (n-y)) ↔ x=y := by
  simp [lunar,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»]; omega

end Talmud.TevetReaders
