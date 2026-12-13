import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 47b:9-11. Rabbi Eliezer adopts the higher school threshold for males and the lower for females.
MODEL: Compare only ages in completed years, assuming the other required evidence. No physiological inference.
-/
namespace Talmud.MixedAgeThresholds
open Catalog

def test (v : Person) (f : Prop) (a : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((20≤a ∨ f ∧ 18≤a))

theorem criterion (a : Nat) :
    test «rabbi-eliezer-b-hyrcanus» True a ∧ ¬test «rabbi-eliezer-b-hyrcanus» False a ↔ a=18 ∨ a=19 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (q : test «rabbi-eliezer-b-hyrcanus» True a) (h : ¬test «rabbi-eliezer-b-hyrcanus» False a) :
    test «rabbi-eliezer-b-hyrcanus» False (a+b) ↔ 20-a≤b ∧ 20-a≤2 := by
  simp [test] at * <;> grind

end Talmud.MixedAgeThresholds
