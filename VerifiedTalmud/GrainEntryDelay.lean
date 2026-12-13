import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:5. Rabbi Yishmael’s fourteen-year reading offers an alternative to overriding a prohibition at entry.
MODEL: Count elapsed years since entry. Compare this delay alone with an immediate reading of the new-grain restriction, setting aside the purchase and positive-command alternatives.
-/
namespace Talmud.GrainEntryDelay
open Catalog

def test (v : Person) (i : Prop) (x : Nat) := v=«rabbi-yishmael-b-elisha» ∧ ((¬i ∨ 7+7≤x))

theorem criterion (x : Nat) :
    test «rabbi-yishmael-b-elisha» False x ∧ ¬test «rabbi-yishmael-b-elisha» True x ↔ x<14 := by
  simp [test] at * <;> grind

theorem boundary (x k : Nat) (q : 7≤x) (h : ¬test «rabbi-yishmael-b-elisha» True x) :
    test «rabbi-yishmael-b-elisha» True (x+k) ↔ 0<k ∧ 7-(x-7)≤k := by
  simp [test] at * <;> grind

end Talmud.GrainEntryDelay
