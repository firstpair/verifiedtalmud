import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 60b:20-21. Rabbi Shimon includes further meal offerings and excludes the two loaves and shewbread by the presence of an altar portion.
MODEL: Use only the distinguishing feature in this comparison. The portion may not exceed the total.
-/
namespace Talmud.AltarPortion
open Catalog

def test (v : Person) (total portion : Nat) := v=«shimon-bar-yochai» ∧ 0<portion ∧ portion≤total

theorem union (a b x y : Nat) (h : x≤a) (k : y≤b) :
    test «shimon-bar-yochai» (a+b) (x+y) ↔ test «shimon-bar-yochai» a x ∨ test «shimon-bar-yochai» b y := by
  simp [test] at * <;> omega

theorem remove (t p k : Nat) (h : test «shimon-bar-yochai» t p) :
    test «shimon-bar-yochai» t (p-k) ↔ k<p := by
  simp [test] at * <;> omega

end Talmud.AltarPortion
