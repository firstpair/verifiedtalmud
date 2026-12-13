import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:2:12. Three scrolls in the courtyard are compared by retaining two readings against one.
MODEL: For each variant encode one reading by true and the other by false. Determine the majority independently at each locus. No unique best manuscript is presumed.
-/
namespace Talmud.ThreeScrollLocalMajority
open Catalog

def test (a b c : Prop) := a ∧ b ∨ b ∧ c ∨ a ∧ c

theorem criterion (a b : Prop) :
    (test a b True ↔ test a b False) ↔ (a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (a b c x y z : Prop) (h : test a b c) (q : test x y z) :
    a ∧ x ∨ b ∧ y ∨ c ∧ z := by
  simp [test] at * <;> grind

end Talmud.ThreeScrollLocalMajority
