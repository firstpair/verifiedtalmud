import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:1:8. Rabbi Shimon rejects combining kinds even in favor of permission. Hebrew gives twenty-two and a half wheat quarters while English reads twenty-three and a half.
MODEL: Use half-quarters and test arithmetic reach of a target by wheat alone versus including the half-quarter barley. Do not adjudicate the textual variant.
-/
namespace Talmud.LentilPoolingVariant
open Catalog

def test (v : Person) (w t : Nat) := v=«shimon-bar-yochai» ∧ (t≤w)

theorem criterion (w t : Nat) :
    ¬test «shimon-bar-yochai» w t ∧ t≤w+1 ↔ t=w+1 := by
  simp [test] at * <;> grind

theorem boundary (t : Nat) :
    test «shimon-bar-yochai» 47 t ∧ ¬test «shimon-bar-yochai» 45 t ↔ t=46 ∨ t=47 := by
  simp [test] at * <;> grind

end Talmud.LentilPoolingVariant
