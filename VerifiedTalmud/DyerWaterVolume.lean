import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:3:3. Rabbi Meir’s reported reason distinguishes recognizable drawn water from mere color change.
MODEL: In the class of dyers’ water, compare the three-log criterion with an alternative that would count appearance alone. Use whole log measures.
-/
namespace Talmud.DyerWaterVolume
open Catalog

def test (v : Person) (b c l : Prop) (x : Nat) := v=«rabbi-meir» ∧ ((b ∧ c ∨ ¬b ∧ l ∧ 3≤x))

theorem criterion (c l : Prop) (x : Nat) :
    test «rabbi-meir» True c l x ∧ ¬test «rabbi-meir» False c l x ↔ c ∧ (¬l ∨ x<3) := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    test «rabbi-meir» False False True (x+y) ∧ ¬test «rabbi-meir» False False True x ∧ ¬test «rabbi-meir» False False True y ↔ x<3 ∧ y<3 ∧ 3≤x+y := by
  simp [test] at * <;> grind

end Talmud.DyerWaterVolume
