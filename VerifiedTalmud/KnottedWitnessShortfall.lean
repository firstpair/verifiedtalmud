import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 8:10:2. Ammi distinguishes two witnesses from three for ordinary and knotted documents.
MODEL: Test numerical sufficiency only. Hold position, eligibility and text fixed.
-/
namespace Talmud.KnottedWitnessShortfall
open Catalog

def test (v : Person) (knotted : Prop) (already extra : Nat) := v=«rabbi-ammi» ∧ 2≤already+extra ∧ (knotted → 3≤already+extra)

theorem criterion (a e : Nat) :
    test «rabbi-ammi» False a e ∧ ¬test «rabbi-ammi» True a e ↔ a+e=2 := by
  simp [test] at * <;> grind

theorem boundary (a e : Nat) :
    test «rabbi-ammi» True a (e+1) ↔ test «rabbi-ammi» False a e := by
  simp [test] at * <;> grind

end Talmud.KnottedWitnessShortfall
