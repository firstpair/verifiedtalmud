import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:5:1-3. The priority lists assume equality and the learned person can precede a higher ranked unlearned one.
MODEL: Model binary learning before ordinary rank, with smaller rank numbers earlier. This is an abstraction from the stated exception.
-/
namespace Talmud.LearningOverridesRank
open Catalog

def test (a b : Prop) (x y : Nat) := (a ∧ ¬b) ∨ ((a ↔ b) ∧ x<y)

theorem criterion (a b c : Prop) (x y z : Nat) (h : test a b x y) (k : test b c y z) :
    test a c x z := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (x y : Nat) (q : x<y) :
    test b a y x ↔ b ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.LearningOverridesRank
