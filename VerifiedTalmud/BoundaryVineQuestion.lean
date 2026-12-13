import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 1:2:3. Rabbi Yirmeyah tests a vine extending over two seah with additional working space.
MODEL: Compare a proposed single-seah cap with coverage of the full canopy plus outside space. No answer is assumed.
-/
namespace Talmud.BoundaryVineQuestion
open Catalog

def test (v : Person) (s c a : Nat) := v=«rabbi-yirmeyah» ∧ (c+a≤s)

theorem criterion (s c : Nat) (h : c≤s) (a : Nat) :
    test «rabbi-yirmeyah» s c a ↔ a≤s-c := by
  simp [test] at * <;> grind

theorem boundary (s a : Nat) (h : 0<s) :
    ¬test «rabbi-yirmeyah» s (2*s) a ∧ (2*s+a)-s=s+a := by
  simp [test] at * <;> grind

end Talmud.BoundaryVineQuestion
