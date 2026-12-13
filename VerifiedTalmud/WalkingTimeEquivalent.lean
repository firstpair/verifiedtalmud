import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:5:18. Jacob bar Aḥa permits waiting the time to walk four cubits.
MODEL: Use a constant positive time per cubit. Count sufficient walking or a sufficient stationary wait as independent alternatives.
-/
namespace Talmud.WalkingTimeEquivalent
open Catalog

def test (v : Person) (walk wait pace : Nat) := v=«rebbi-jacob-b-ada» ∧ (4≤walk ∨ 4*pace≤wait)

theorem criterion (w p t : Nat) (_h : w<4) :
    test «rebbi-jacob-b-ada» w t p ↔ p≤t/4 := by
  simp [test] at * <;> omega

theorem boundary (w p : Nat) (_h : 0<p) :
    test «rebbi-jacob-b-ada» w (4*p-1) p ↔ 4≤w := by
  simp [test] at * <;> grind

end Talmud.WalkingTimeEquivalent
