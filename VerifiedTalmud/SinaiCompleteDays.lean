import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 62a:4-5. Moses infers two complete days beyond the current partial day by analogy to tomorrow with its night.
MODEL: Number the current day zero, assume its night has passed and require two full days before the next event. Compare to crediting the partial day.
-/
namespace Talmud.SinaiCompleteDays
open Catalog

def test (v : Person) (s t : Nat) := v=«moses» ∧ (0<s ∧ s+2≤t)

theorem criterion (t : Nat) :
    test «moses» 1 t ∧ ¬test «moses» 2 t ↔ t=3 := by
  simp [test] at * <;> grind

theorem boundary (s t : Nat) (h : test «moses» s t) :
    3≤t ∧ (t=3 → s=1) := by
  simp [test] at * <;> grind

end Talmud.SinaiCompleteDays
