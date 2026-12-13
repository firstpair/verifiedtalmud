import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:5:12. Yehuda permits the wedding house, Yose the mourning house, and Shimon both. Meir permits neither.
MODEL: Treat the two venues as mutually exclusive and compare permissions.
-/
namespace Talmud.TwoHouseLighting
open Catalog

def test (v : Person) (wedding : Prop) := v=«rabbi-yehudah-b-ilai» ∧ wedding ∨ v=«rabbi-yose-b-chalafta» ∧ ¬wedding ∨ v=«shimon-bar-yochai»

theorem criterion (w : Prop) :
    test «shimon-bar-yochai» w ↔ test «rabbi-yehudah-b-ilai» w ∨ test «rabbi-yose-b-chalafta» w := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (w : Prop) :
    ¬(test «rabbi-yehudah-b-ilai» w ∧ test «rabbi-yose-b-chalafta» w) ∧ (test «rabbi-yehudah-b-ilai» w ↔ test «rabbi-yose-b-chalafta» (¬w)) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

end Talmud.TwoHouseLighting
