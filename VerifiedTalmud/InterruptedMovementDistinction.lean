import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:1:21. Rabbi Ila distinguishes moving aside during prayer from interrupting prayer.
MODEL: For the reported approaching threat and passing traffic compare a necessary change of position with interruption of recitation. This models a textual contrast only.
-/
namespace Talmud.InterruptedMovementDistinction
open Catalog

def test (v : Person) (a m i : Prop) := v=«rabbi-ila-jerusalem» ∧ ((a → m) ∧ ¬i)

theorem criterion (a m i : Prop) (q : test «rabbi-ila-jerusalem» a m i) (h : a) :
    m ∧ ¬(m → i) ∧ ¬test «rabbi-ila-jerusalem» a False i := by
  simp [test] at * <;> grind

theorem boundary (a i : Prop) :
    (test «rabbi-ila-jerusalem» a True i ∧ ¬test «rabbi-ila-jerusalem» a False i) ↔ a ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.InterruptedMovementDistinction
