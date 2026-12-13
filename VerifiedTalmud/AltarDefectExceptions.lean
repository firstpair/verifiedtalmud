import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 84a:7. Rabbi Yehuda makes exceptions where Rabbi Shimon applies the sanctuary-origin criterion.
MODEL: Compare retention after ascent within the listed cases and other sanctuary-origin defects, assuming agreement outside the stated exceptions.
-/
namespace Talmud.AltarDefectExceptions
open Catalog

def test (v : Person) (k e : Prop) := k ∧ (v=«rabbi-yehudah-b-ilai» ∧ ¬e ∨ v=«shimon-bar-yochai»)

theorem criterion (k e : Prop) :
    test «shimon-bar-yochai» k e ∧ ¬test «rabbi-yehudah-b-ilai» k e ↔ k ∧ e := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (k e : Prop) :
    (test «rabbi-yehudah-b-ilai» k e ↔ test «shimon-bar-yochai» k e) ↔ (e → ¬k) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.AltarDefectExceptions
