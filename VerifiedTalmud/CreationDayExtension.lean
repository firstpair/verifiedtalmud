import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:1:13. Rabbi Yonah reasons outward from the sixth day to the other days of creation while excluding precreation from that analogy.
MODEL: Test membership in the six-day class by counting back from the sixth, without resolving subsequent categories of inquiry.
-/
namespace Talmud.CreationDayExtension
open Catalog

def test (v : Person) (d k : Nat) := v=«rabbi-yonah» ∧ (1≤d ∧ d≤6 ∧ d+k=6)

theorem criterion (d k : Nat) (h : test «rabbi-yonah» d k) :
    k<6 ∧ (k=5 ↔ d=1) := by
  simp [test] at * <;> grind

theorem boundary (d k j : Nat) (h : test «rabbi-yonah» d k) :
    test «rabbi-yonah» (d-j) (k+j) ↔ j<d := by
  simp [test] at * <;> grind

end Talmud.CreationDayExtension
