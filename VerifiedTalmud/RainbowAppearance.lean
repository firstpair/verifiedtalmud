import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 59a:12. Joshua ben Levi calls for falling on one’s face before a rainbow. The western objection invokes the appearance of worship.
MODEL: Compare following the first instruction with avoiding apparent worship as separate constraints. No final practice inferred.
-/
namespace Talmud.RainbowAppearance
open Catalog

def test (v : Person) (seen bow appearance : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (seen → bow) ∧ ¬(bow ∧ appearance)

theorem criterion (s a : Prop) :
    (∃ b, test «rabbi-yehoshua-b-levi» s b a) ↔ ¬(s ∧ a) := by
  constructor
  · rintro ⟨b,h⟩
    simp [test] at * <;> grind
  · intro h
    exact ⟨s,by simp [test] at * <;> grind⟩

theorem boundary (s a : Prop) :
    test «rabbi-yehoshua-b-levi» s True a ∧ test «rabbi-yehoshua-b-levi» s False a ↔ ¬s ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.RainbowAppearance
