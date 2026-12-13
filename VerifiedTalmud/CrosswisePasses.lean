import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:9:2. Rabbi Jonah qualifies the winepress permission by prior crosswise treading.
MODEL: Treat this as a necessary condition in each direction. Leave the challenge from the earlier teaching open.
-/
namespace Talmud.CrosswisePasses
open Catalog

def test (v : Person) (lengthwise across : Nat) := v=«rabbi-yonah» ∧ 0<lengthwise ∧ 0<across

theorem pool (a b c d : Nat) (h : ¬test «rabbi-yonah» a b) (k : ¬test «rabbi-yonah» c d) :
    test «rabbi-yonah» (a+c) (b+d) ↔ 0<a ∧ 0<d ∨ 0<c ∧ 0<b := by
  simp [test] at * <;> omega

theorem bound (a b : Nat) (h : test «rabbi-yonah» a b) :
    2≤a+b ∧ (a+b=2 ↔ a=b ∧ a=1) := by
  simp [test] at * <;> omega

end Talmud.CrosswisePasses
