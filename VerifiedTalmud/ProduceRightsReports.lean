import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 48a:3-4. The text explains why both Rabbi Yohanan’s and Resh Lakish’s views must be reported for both kinds of purchase.
MODEL: Compare constant recitation rulings with a hypothetical split permitting recitation only where the original intent concerned the land itself. The flags are produce-only and Jubilee-case recitation.
-/
namespace Talmud.ProduceRightsReports
open Catalog

def test (v : Person) (p j : Prop) := v=«rabbi-shimon-b-lakish» ∧ ¬p ∧ ¬j ∨ v=«rabbi-yochanan-b-napacha» ∧ p ∧ j

theorem criterion (p j : Prop) :
    test «rabbi-shimon-b-lakish» p j ∨ test «rabbi-yochanan-b-napacha» p j ↔ (p ↔ j) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p j : Prop) (h : test «rabbi-shimon-b-lakish» p j) :
    ¬test «rabbi-shimon-b-lakish» p True ∧ ¬test «rabbi-yochanan-b-napacha» p True ∧ test «rabbi-yochanan-b-napacha» True True := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ProduceRightsReports
