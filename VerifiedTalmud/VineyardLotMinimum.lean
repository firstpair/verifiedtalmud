import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 12a:12. Sumakhos specifies a minimum of three kav for an unspecified vineyard portion.
MODEL: Use whole kav of sowing area. Apply the rule independently to two unspecified sales out of a single vineyard, without converting to the separate Babylonian vine measure.
-/
namespace Talmud.VineyardLotMinimum
open Catalog

def test (v : Person) (x y z : Nat) := v=«sumkhos» ∧ (3≤x ∧ 3≤y ∧ x+y≤z)

theorem criterion (x y z : Nat) (h : test «sumkhos» x y z) :
    6≤z ∧ (z=6 → x=y) := by
  simp [test] at * <;> grind

theorem boundary (x y z t : Nat) (h : test «sumkhos» x y z) :
    test «sumkhos» (x+t) (y-t) z ↔ 3+t≤y := by
  simp [test] at * <;> omega

end Talmud.VineyardLotMinimum
