import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 34b:7. Rabbi Meir reverses the order of changing clothes and the first sanctification at the Hall of Parva.
MODEL: Track the position of first sanctification, undressing and immersion. Both preparatory acts precede immersion and each occupies its own slot. Compare Rabbi Meir to the unnamed order.
-/
namespace Talmud.ParvaOrderSwap
open Catalog

def test (v : Person) (b : Prop) (s d i : Nat) := v=«rabbi-meir» ∧ (s<i ∧ d<i ∧ (b ∧ d<s ∨ ¬b ∧ s<d))

theorem criterion (s d i : Nat) :
    test «rabbi-meir» True s d i ↔ test «rabbi-meir» False d s i := by
  simp [test] at * <;> grind

theorem boundary (s d i : Nat) (h : test «rabbi-meir» True s d i) :
    d+2≤i ∧ (i=d+2 → s=d+1) := by
  simp [test] at * <;> grind

end Talmud.ParvaOrderSwap
