import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 133a:1. Rabbi Yoshiah invokes the wording and Rabbi Yonatan argues from the stricter Sabbath.
MODEL: Compare sufficiency of the offered textual basis with the inference, conditional on both the precedent and the severity transfer.
-/
namespace Talmud.CompetingTextualRoutes
open Catalog

def test (v : Person) (t p s : Prop) := v=«rabbi-yoshiah» ∧ t ∨ v=«rabbi-yonatan» ∧ p ∧ s

theorem criterion (t p s : Prop) :
    test «rabbi-yoshiah» t p s ∧ ¬test «rabbi-yonatan» t p s ↔ t ∧ (¬p ∨ ¬s) := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

theorem boundary (t p s : Prop) :
    (test «rabbi-yoshiah» t p s ↔ test «rabbi-yonatan» t p s) ∧ t ↔ t ∧ p ∧ s := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

end Talmud.CompetingTextualRoutes
