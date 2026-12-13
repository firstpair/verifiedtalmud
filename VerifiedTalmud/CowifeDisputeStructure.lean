import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:6:3. Rav and Rabbi Yohanan forbid while Resh Lakish permits the co-wife in the stated case.
MODEL: Compare the three explicit rulings as an agreement pattern, without deciding the issue by vote.
-/
namespace Talmud.CowifeDisputeStructure
open Catalog

def test (v : Person) (p : Prop) := (v=«rav» ∨ v=«rabbi-yochanan-b-napacha») ∧ ¬p ∨ v=«rabbi-shimon-b-lakish» ∧ p

theorem criterion (p : Prop) :
    test «rav» p ∧ test «rabbi-yochanan-b-napacha» p ↔ ¬test «rabbi-shimon-b-lakish» p := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (p : Prop) :
    (test «rav» p ∨ test «rabbi-yochanan-b-napacha» p) ∧ (test «rabbi-yochanan-b-napacha» p ∨ test «rabbi-shimon-b-lakish» p) ∧ (test «rabbi-shimon-b-lakish» p ∨ test «rav» p) ↔ ¬p := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.CowifeDisputeStructure
