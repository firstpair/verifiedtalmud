import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 59a:12. The views differ on allowing for avoided weakening of the vine, without identifying which is which.
MODEL: Compare assessed loss before and after deducting a possible saving, floored at zero.
-/
namespace Talmud.SavedVineCost
open Catalog

def test (gross saving net : Nat) := net=gross-saving

theorem criterion (g s n : Nat) (h : test g s n) :
    n+min g s=g ∧ (n=g ↔ g=0 ∨ s=0) := by
  simp [test] at * <;> omega

theorem boundary (g t s n : Nat) (h : test g s n) (q : 0<n) :
    test g t n ↔ t=s := by
  simp [test] at * <;> grind

end Talmud.SavedVineCost
