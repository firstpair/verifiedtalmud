import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:13. Rabbi Shimon ben Yohai reports Rabbi Tarfon’s analogy from Sabbath to the Day of Atonement.
MODEL: Restrict to the proposed exclusion of monetary liability in the presence of the compared consequence. Distinguish an independent monetary cause from whether payment survives. No decision on the further question.
-/
namespace Talmud.TarfonMonetaryBar
open Catalog

def test (v w : Person) (c m p : Prop) := v=«shimon-bar-yochai» ∧ w=«rabbi-tarfon» ∧ (p ↔ m ∧ ¬c)

theorem criterion (c m p : Prop) (q : test «shimon-bar-yochai» «rabbi-tarfon» c m p) (h : m) :
    (¬p ↔ c) ∧ ¬test «shimon-bar-yochai» «rabbi-tarfon» (¬c) m p := by
  simp [test,«shimon-bar-yochai»,«rabbi-tarfon»] at * <;> grind

theorem boundary (c m : Prop) :
    (test «shimon-bar-yochai» «rabbi-tarfon» c m False ∧ test «shimon-bar-yochai» «rabbi-tarfon» (¬c) m False) ↔ ¬m := by
  simp [test,«shimon-bar-yochai»,«rabbi-tarfon»] at * <;> grind

end Talmud.TarfonMonetaryBar
