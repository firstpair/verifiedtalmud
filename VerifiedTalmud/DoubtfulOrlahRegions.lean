import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:7:1. The Mishnah gives different rules for doubtful orlah according to the region and witnessing harvest.
MODEL: Consider a shipment with x cases in Israel, y in Syria, z abroad and w directly witnessed abroad. Restrict to the doubtful purchase scenarios with w among z.
-/
namespace Talmud.DoubtfulOrlahRegions
open Catalog

def test (x y z w a : Nat) := w≤z ∧ a+w=y+z ∧ a≤x+y+z

theorem criterion (x y z a : Nat) :
    test x y z 0 a ↔ a=y+z := by
  simp [test] at * <;> grind

theorem boundary (x y z w a : Nat) (q : test x y z w a) :
    x+y+z-a=x+w ∧ (a=x+y+z ↔ x=0 ∧ w=0) := by
  simp [test] at * <;> omega

end Talmud.DoubtfulOrlahRegions
