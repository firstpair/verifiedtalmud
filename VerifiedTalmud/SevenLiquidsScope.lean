import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:12. Jonah reads Yehoshua ben Levi’s seven-fluid statement as concerning challah and therefore also impurity.
MODEL: Compare Jonah’s reading to the proposed impurity-only interpretation. Test scope of the statement rather than status of a specific dough.
-/
namespace Talmud.SevenLiquidsScope
open Catalog

def test (v : Person) (reader : Person) (narrow challah impurity : Prop) := v=«rabbi-yehoshua-b-levi» ∧ reader=«rabbi-yonah» ∧ impurity ∧ (challah ↔ ¬narrow)

theorem criterion (c i : Prop) :
    (∃ n : Prop, test «rabbi-yehoshua-b-levi» «rabbi-yonah» n c i) ↔ i := by
  constructor
  · rintro ⟨n,h⟩
    exact h.2.2.1
  · intro h
    exact ⟨¬c,by simp [test,h]⟩

theorem boundary (n c i : Prop) (_h : test «rabbi-yehoshua-b-levi» «rabbi-yonah» n c i) :
    (i ∧ ¬c ↔ n) ∧ (c → i) := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yonah»] at * <;> grind

end Talmud.SevenLiquidsScope
