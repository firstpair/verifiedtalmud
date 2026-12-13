import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 90b:13. Rabbi Yonatan reads the herd or flock language as permitting either class without requiring both.
MODEL: Record which of the two classes is represented. Exclude birds from this choice.
-/
namespace Talmud.HerdFlockChoice
open Catalog

def test (v : Person) (herd flock : Nat) := v=«rabbi-yonatan» ∧ 0<herd+flock

theorem difference (h f : Nat) :
    (test «rabbi-yonatan» h f ∧ ¬(0<h ∧ 0<f)) ↔ (h=0 ∧ 0<f) ∨ (f=0 ∧ 0<h) := by
  simp [test] at * <;> omega

theorem stable (h f : Nat) :
    (test «rabbi-yonatan» h 0 ∧ test «rabbi-yonatan» 0 f) ↔ 0<h ∧ 0<f := by
  simp [test] at * <;> omega

end Talmud.HerdFlockChoice
