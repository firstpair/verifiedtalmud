import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 17a:17-18. Rabbi Yehoshua ben Levi’s place restriction is tested against moving altar liquids.
MODEL: Compare requiring continued presence with the reply that fixes purity by the place of exposure. Track the stated liquids and hold all other conditions fixed.
-/
namespace Talmud.AltarLiquidMove
open Catalog

def test (v : Person) (r i o : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (i ∧ (r → o))

theorem criterion (i o : Prop) :
    test «rabbi-yehoshua-b-levi» False i o ∧ ¬test «rabbi-yehoshua-b-levi» True i o ↔ i ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (i o : Prop) :
    (test «rabbi-yehoshua-b-levi» False i o ↔ test «rabbi-yehoshua-b-levi» False o i) ↔ (i ↔ o) := by
  simp [test] at * <;> grind

end Talmud.AltarLiquidMove
