import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:1:5. Rabbi Jeremiah reports a cooking explanation from Rabbi Hiyya bar Abba, challenged by the professional distinction.
MODEL: Compare a ban explained solely by cooking with a permission based on professional origin in the objection’s cases, leaving the subsequent knowledge qualification aside.
-/
namespace Talmud.SauceCookingObjection
open Catalog

def test (v w : Person) (p c x : Prop) := v=«rabbi-yirmeyah» ∧ w=«rabbi-chiyya-b-abba» ∧ ((x ↔ c) ∧ (x ↔ ¬p))

theorem criterion (p c : Prop) :
    test «rabbi-yirmeyah» «rabbi-chiyya-b-abba» p c True ∨ test «rabbi-yirmeyah» «rabbi-chiyya-b-abba» p c False ↔ (p ↔ ¬c) := by
  simp [test,«rabbi-yirmeyah»,«rabbi-chiyya-b-abba»] at * <;> grind

theorem boundary (p c x : Prop) (h : test «rabbi-yirmeyah» «rabbi-chiyya-b-abba» p c x) :
    test «rabbi-yirmeyah» «rabbi-chiyya-b-abba» (¬p) (¬c) (¬x) ∧ ¬test «rabbi-yirmeyah» «rabbi-chiyya-b-abba» (¬p) c x := by
  simp [test,«rabbi-yirmeyah»,«rabbi-chiyya-b-abba»] at * <;> grind

end Talmud.SauceCookingObjection
