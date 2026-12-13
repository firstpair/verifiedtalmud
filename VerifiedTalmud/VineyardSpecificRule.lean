import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 1:4:7. Rabbi Yishmael removes an item singled out for a new rule from the general class. The Sages retain the general rule alongside it.
MODEL: Compare derivability from the general class and explicit mention only. Omit the separate argument contrasting fallen berries and olives.
-/
namespace Talmud.VineyardSpecificRule
open Catalog

def test (v : Person) (retain included singled explicitRule : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (explicitRule ∨ (included ∧ (retain ∨ ¬singled)))

theorem criterion (i s e : Prop) :
    test «rabbi-yishmael-b-elisha» True i s e ∧ ¬test «rabbi-yishmael-b-elisha» False i s e ↔ i ∧ s ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (i s : Prop) :
    (test «rabbi-yishmael-b-elisha» False i s True ∧ ¬test «rabbi-yishmael-b-elisha» False i s False) ∧ test «rabbi-yishmael-b-elisha» True i s False ↔ i ∧ s := by
  simp [test] at * <;> grind

end Talmud.VineyardSpecificRule
