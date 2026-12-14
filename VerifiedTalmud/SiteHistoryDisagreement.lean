import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 46b:3. Rabbi Yoshiah and Rabbi Yonatan differ about requiring an unworked past.
MODEL: Restrict attention to the disputed historical test and hold future abstention fixed. Count either sowing or working as prior use.
-/
namespace Talmud.SiteHistoryDisagreement
open Catalog

def test (v : Person) (s w p : Prop) := ¬p ∧ (v=«rabbi-yonatan» ∨ (v=«rabbi-yoshiah» ∧ ¬s ∧ ¬w))

theorem criterion (s w p : Prop) :
    test «rabbi-yonatan» s w p ∧ ¬test «rabbi-yoshiah» s w p ↔ ¬p ∧ (s ∨ w) := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

theorem boundary (s w p : Prop) (h : test «rabbi-yonatan» s w p) :
    (test «rabbi-yoshiah» False w p ∧ test «rabbi-yoshiah» s False p ↔ test «rabbi-yoshiah» s w p) := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

end Talmud.SiteHistoryDisagreement
