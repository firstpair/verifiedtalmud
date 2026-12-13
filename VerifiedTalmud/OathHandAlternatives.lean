import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 1:2:4. Rabbi Mattaniah invokes the verse mentioning both hands to support either hand formula.
MODEL: Compare the separate oath formulas to a stricter requirement of both. Use the Hebrew oath designation and consider these formulas alone.
-/
namespace Talmud.OathHandAlternatives
open Catalog

def test (v : Person) (b r l : Prop) := v=«rebbi-mattaniah» ∧ (((r ∨ l) ∧ (b → r ∧ l)))

theorem criterion (r l : Prop) :
    test «rebbi-mattaniah» False r l ∧ ¬test «rebbi-mattaniah» True r l ↔ (r ↔ ¬l) := by
  simp [test] at * <;> grind

theorem boundary (r l : Prop) :
    (test «rebbi-mattaniah» False r l ↔ test «rebbi-mattaniah» True r l) ↔ (r ↔ l) := by
  simp [test] at * <;> grind

end Talmud.OathHandAlternatives
