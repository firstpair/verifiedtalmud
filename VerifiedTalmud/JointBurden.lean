import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 1:3:2. Rabbi Yishmael’s citation supports including women in the laws of damage. The paragraph also illustrates a loss shared equally.
MODEL: Combine equal applicability with the separate half-damage illustration. Use exactly divisible losses, with no claim attributing the split itself to Rabbi Yishmael.
-/
namespace Talmud.JointBurden
open Catalog

def test (v : Person) (woman : Prop) (loss paid : Nat) := (woman → v=«rabbi-yishmael-b-elisha») ∧ 2*paid=loss

theorem balance (w : Prop) (l p : Nat) (h : test «rabbi-yishmael-b-elisha» w l p) :
    l-p=p ∧ p≤l := by
  simp [test] at * <;> grind

theorem symmetry (l p q : Nat) (h : test «rabbi-yishmael-b-elisha» True l p) :
    test «rabbi-yishmael-b-elisha» False l q ↔ q=p := by
  simp [test] at * <;> grind

end Talmud.JointBurden
