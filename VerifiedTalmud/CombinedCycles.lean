import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 10b:11-13. Rabbi Elazar proposes joining pregnancy and nursing intervals. The baraita includes two plus one and equal halves of three cycles.
MODEL: Count nonoverlapping half cycles for the threshold only.
-/
namespace Talmud.CombinedCycles
open Catalog

def test (v : Person) (pregnancy nursing : Nat) := v=«rabbi-elazar-b-pedat» ∧ 6≤pregnancy+nursing

theorem mix (a b : Nat) :
    (test «rabbi-elazar-b-pedat» a b ∧ b<6) ↔ 6-a≤b ∧ b<6 := by
  simp [test] at * <;> omega

theorem equal (n : Nat) :
    test «rabbi-elazar-b-pedat» n n ↔ 3≤n := by
  simp [test] at * <;> omega

end Talmud.CombinedCycles
