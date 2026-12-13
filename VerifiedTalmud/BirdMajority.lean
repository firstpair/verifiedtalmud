import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 27a:1. The Mishnah accepts a majority of one in a bird and Rabbi Yehuda adds a further requirement.
MODEL: Compare the integral threshold and the additional condition in bird cases alone, with no operational procedure.
-/
namespace Talmud.BirdMajority
open Catalog

def test (v : Person) (total part : Nat) (extra : Prop) := v=«rabbi-yehudah-b-ilai» ∧ total<2*part ∧ extra

theorem threshold (n p : Nat) (e : Prop) :
    test «rabbi-yehudah-b-ilai» n p e ↔ n/2<p ∧ e := by
  simp [test] at * <;> grind

theorem separation (n p : Nat) (e : Prop) :
    (n<2*p ∧ ¬test «rabbi-yehudah-b-ilai» n p e) ↔ n<2*p ∧ ¬e := by
  simp [test] at * <;> grind

end Talmud.BirdMajority
