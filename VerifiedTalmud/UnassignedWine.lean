import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 58a:7. Rabbi Yehoshua ben Levi explains opposite rulings by the two diners, one of whom is Rabbi Yose ben Nehorai.
MODEL: Track only the two extreme rulings. Never assign the unnamed stricter ruling to either diner.
-/
namespace Talmud.UnassignedWine
open Catalog

def test (judge participant : Person) (yoseStrict otherStrict : Prop) := judge=«rabbi-yehoshua-b-levi» ∧ participant=«rebbi-yose-b-rebbi-nahorai» ∧ ¬(yoseStrict ↔ otherStrict)

theorem possible (y : Prop) :
    ∃ o : Prop, test «rabbi-yehoshua-b-levi» «rebbi-yose-b-rebbi-nahorai» y o := by
  exact ⟨¬y,by simp [test]⟩

theorem unique (y a b : Prop) (h : test «rabbi-yehoshua-b-levi» «rebbi-yose-b-rebbi-nahorai» y a) (k : test «rabbi-yehoshua-b-levi» «rebbi-yose-b-rebbi-nahorai» y b) :
    a ↔ b := by
  simp [test,«rabbi-yehoshua-b-levi»,«rebbi-yose-b-rebbi-nahorai»] at * <;> grind

end Talmud.UnassignedWine
