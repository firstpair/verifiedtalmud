import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:1:17. Rabbi Yishmael son of Rabbi Yose responds to the mustard-seed example under an any-amount rule.
MODEL: Use natural units for the literary comparison between a positive amount and a fixed minimum. No physiological test is asserted.
-/
namespace Talmud.MinimalEvidenceQuantity
open Catalog

def test (v : Person) (x : Nat) := v=«rabbi-yishmael-b-yose» ∧ (0<x)

theorem criterion (a b : Nat) :
    test «rabbi-yishmael-b-yose» (a+b) ↔ (test «rabbi-yishmael-b-yose» a ∨ test «rabbi-yishmael-b-yose» b) := by
  simp [test] at * <;> grind

theorem boundary (a x : Nat) (h : test «rabbi-yishmael-b-yose» a) :
    test «rabbi-yishmael-b-yose» x ∧ x<a ↔ 1≤x ∧ x≤a-1 := by
  simp [test] at * <;> grind

end Talmud.MinimalEvidenceQuantity
