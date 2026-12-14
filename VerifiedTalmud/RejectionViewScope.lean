import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 64b:4-6. Rav narrows his denial of permanent rejection to the Sages while Rabbi Yohanan accepts rejection.
MODEL: Compare only whether the initial loss of fitness persists in this case. A flag selects Rabbi Yehuda’s position in the Mishnah, not the separate treatment of communal offerings.
-/
namespace Talmud.RejectionViewScope
open Catalog

def test (v : Person) (y r : Prop) := (v=«rav» ∧ (r ↔ y)) ∨ (v=«rabbi-yochanan-b-napacha» ∧ r)

theorem criterion (y r : Prop) :
    test «rav» y r ∧ test «rabbi-yochanan-b-napacha» y r ↔ y ∧ r := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (y r : Prop) :
    test «rav» y r ∧ test «rabbi-yochanan-b-napacha» y (¬r) ↔ ¬y ∧ ¬r := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RejectionViewScope
