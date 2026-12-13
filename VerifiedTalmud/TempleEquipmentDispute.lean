import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 4:2:4. Rabbi Yehuda Gerogrot reports Rabbi Meir’s equipment list against the Sages’ basin and base rule.
MODEL: Compare these two obstruction lists as standalone tests before distinguishing services. Let t and a indicate completeness of the table and lamp group and the altars and curtains group respectively, b basin and base, m the first list and p passage of the selected test.
-/
namespace Talmud.TempleEquipmentDispute
open Catalog

def test (v w : Person) (t a b m p : Prop) := v=«rebbi-jehudah-dried-figs» ∧ w=«rabbi-meir» ∧ ((p ↔ (m ∧ t ∧ a) ∨ (¬m ∧ b)))

theorem criterion (t a b : Prop) :
    test «rebbi-jehudah-dried-figs» «rabbi-meir» t a b True False ∧ test «rebbi-jehudah-dried-figs» «rabbi-meir» t a b False True ↔ b ∧ (¬t ∨ ¬a) := by
  simp [test,«rebbi-jehudah-dried-figs»,«rabbi-meir»] at * <;> grind

theorem boundary (t a b p : Prop) :
    test «rebbi-jehudah-dried-figs» «rabbi-meir» t a b True p ∧ test «rebbi-jehudah-dried-figs» «rabbi-meir» t a b False p ↔ (b ↔ t ∧ a) ∧ (b ↔ p) := by
  simp [test,«rebbi-jehudah-dried-figs»,«rabbi-meir»] at * <;> grind

end Talmud.TempleEquipmentDispute
