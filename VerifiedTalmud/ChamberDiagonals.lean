import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 102a:4-6. The Gemara tests a twenty-cubit examination against Rabbi Shimon’s twenty-two and the Rabbis’ eighteen.
MODEL: Use the passage’s approximate two-cubit increment per diagonal. No exact Euclidean claim.
-/
namespace Talmud.ChamberDiagonals
open Catalog

def test (v : Person) (diagonals span : Nat) := v=«shimon-bar-yochai» ∧ diagonals≤2 ∧ span+4=22+2*diagonals

theorem solution (n : Nat) :
    test «shimon-bar-yochai» n 20 ↔ n=1 := by
  simp [test] at * <;> omega

theorem ambiguity (n s : Nat) (p : test «shimon-bar-yochai» n s) :
    s=22 ↔ n=2 := by
  simp [test] at * <;> omega

end Talmud.ChamberDiagonals
