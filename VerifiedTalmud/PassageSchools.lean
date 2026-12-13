import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 75a:16-17. Rabbi Yannai identifies three approaches to inner residents passing through the outer court.
MODEL: Encode neither, only restricted passage and every passage by thresholds zero, one and two.
-/
namespace Talmud.PassageSchools
open Catalog

def test (v : Person) (threshold : Nat) (restricted : Bool) := v=«rabbi-yannai» ∧ (if restricted then 1 else 2)≤threshold

theorem middle (n : Nat) :
    (test «rabbi-yannai» n true ∧ ¬test «rabbi-yannai» n false) ↔ n=1 := by
  simp [test] at * <;> omega

theorem recover (x y : Nat) (p : x≤2) (q : y≤2) :
    (∀ r, test «rabbi-yannai» x r ↔ test «rabbi-yannai» y r) ↔ x=y := by
  constructor
  · intro h; have a:=h true; have b:=h false; simp [test] at a b; omega
  · intro k; rw [k]; simp

end Talmud.PassageSchools
