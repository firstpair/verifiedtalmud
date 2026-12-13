import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:2:3. Bar Kappara reads a progression from three to five to seven for the three stages.
MODEL: Track the smallest staged panel with no replacements, using x and y for additional participants and n for final attendance.
-/
namespace Talmud.BlessingPanelProgression
open Catalog

def test (v : Person) (x y n : Nat) := v=«bar-kappara» ∧ (3+x=5 ∧ 5+y=n ∧ n=7)

theorem criterion (x y n : Nat) (q : test «bar-kappara» x y n) :
    x=y ∧ x+y=n-3 ∧ 3<x+y := by
  simp [test] at * <;> grind

theorem boundary (x y n a b : Nat) (q : test «bar-kappara» x y n) (r : a+b=x+y) :
    3+a=5 ↔ a=x ∧ b=y := by
  simp [test] at * <;> grind

end Talmud.BlessingPanelProgression
