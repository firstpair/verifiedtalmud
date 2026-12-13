import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:5:2. The ingredient weights are accounted for by 365 daily portions and three extra units.
MODEL: Use the eleven specified weights measured in maneh. Let d denote daily units consumed and s the remaining special reserve when all daily and special uses are accounted for. Exclude separately measured additives.
-/
namespace Talmud.AnnualIncenseBalance
open Catalog

def test (d s : Nat) := 4*70+4*16+12+3+9=d+s

theorem criterion (d s : Nat) (h : test d s) :
    (d=365 ↔ s=3) ∧ (365<d ↔ s<3) := by
  simp [test] at * <;> omega

theorem boundary (d s k : Nat) (h : test d s) :
    test (d+k) (s-k) ↔ k≤s := by
  simp [test] at * <;> omega

end Talmud.AnnualIncenseBalance
