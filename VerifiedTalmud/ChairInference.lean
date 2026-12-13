import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 32a:17. Moses argues from three supports failing to one failing all the more.
MODEL: Use a monotone threshold in number of supports as a reconstruction of the analogy.
-/
namespace Talmud.ChairInference
open Catalog

def test (v : Person) (required supports : Nat) := v=«moses» ∧ required≤supports

theorem weaker (r n : Nat) (h : ¬test «moses» r 3) (k : n≤3) :
    ¬test «moses» r n := by
  simp [test] at * <;> omega

theorem converse (r : Nat) :
    (¬test «moses» r 1 ∧ test «moses» r 3) ↔ r=2 ∨ r=3 := by
  simp [test] at * <;> omega

end Talmud.ChairInference
