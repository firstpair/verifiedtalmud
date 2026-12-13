import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 1:4:2. Yoḥanan cites Tarfon on harm in the injured party’s domain.
MODEL: Measure compensation in half-units. Compare full and half awards, without importing liability limits.
-/
namespace Talmud.PremisesCompensation
open Catalog

def award (v : Option Person) (n : Nat) :=
  if v=some «rabbi-tarfon» then 2*n else n

theorem identify (a b : Nat) :
    award (some «rabbi-tarfon») a = award none b ↔ b=2*a := by
  simp [award]; omega

theorem reclassify (x y k : Nat) (h : k≤y) :
    award (some «rabbi-tarfon») (x+k) + award none (y-k) = award (some «rabbi-tarfon») x + award none y + k := by
  simp [award]; omega

end Talmud.PremisesCompensation
