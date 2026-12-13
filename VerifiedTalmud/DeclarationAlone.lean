import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 2:2:11. Rabbi Zeira contrasts tithe alone and teruma alone. Rabbi Ila’s concluding statement as translated includes teruma alone.
MODEL: Compare independent triggers under the English declarative reading of the final line. Restrict to tithe and teruma.
-/
namespace Talmud.DeclarationAlone
open Catalog

def test (v : Person) (m t : Prop) := v=«rav-zera» ∧ m ∨ v=«rabbi-ila-jerusalem» ∧ (m ∨ t)

theorem criterion (m t : Prop) :
    test «rabbi-ila-jerusalem» m t ∧ ¬test «rav-zera» m t ↔ t ∧ ¬m := by
  simp [test,«rav-zera»,«rabbi-ila-jerusalem»] at * <;> grind

theorem boundary (m t : Prop) (h : test «rabbi-ila-jerusalem» m t) :
    (test «rav-zera» m t ↔ ¬(t ∧ ¬m)) := by
  simp [test,«rav-zera»,«rabbi-ila-jerusalem»] at * <;> grind

end Talmud.DeclarationAlone
