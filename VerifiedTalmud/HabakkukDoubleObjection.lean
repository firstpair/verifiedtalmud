import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 149b:8. The proposed split of the verse between Nebuchadnezzar and Zedekiah encounters textual and responsibility objections.
MODEL: Test a reading that needs both a divided address and a defensible ground for blaming the second party. The two objections are considered independently.
-/
namespace Talmud.HabakkukDoubleObjection
open Catalog

def test (v w : Person) (u b : Prop) := v=«nebuchadnezzar» ∧ w=«zedekiah» ∧ (¬u ∧ b)

theorem criterion (u b : Prop) :
    ¬test «nebuchadnezzar» «zedekiah» False b ∧ ¬test «nebuchadnezzar» «zedekiah» u True ↔ u ∧ ¬b := by
  simp [test,«nebuchadnezzar»,«zedekiah»] at * <;> grind

theorem boundary (u b : Prop) (h : ¬test «nebuchadnezzar» «zedekiah» u b) :
    test «nebuchadnezzar» «zedekiah» False b ∨ test «nebuchadnezzar» «zedekiah» u True ↔ (u ↔ b) := by
  simp [test,«nebuchadnezzar»,«zedekiah»] at * <;> grind

end Talmud.HabakkukDoubleObjection
