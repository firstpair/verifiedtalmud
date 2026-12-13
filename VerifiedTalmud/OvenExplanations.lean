import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 30b:2-4. Rav Ashi first distinguishes the metal oven from earthenware. The alternative distinguishes heating from within.
MODEL: Compare the two proposed explanations of unlike outcomes, without a practical procedure.
-/
namespace Talmud.OvenExplanations
open Catalog

def test (v : Person) (metal : Prop) := v=«rav-ashi» ∧ metal

theorem separate (m i : Prop) :
    ¬(test «rav-ashi» m ↔ i) ↔ (m ∧ ¬i) ∨ (i ∧ ¬m) := by
  simp [test] at * <;> grind

theorem fixed (m i j : Prop) (h : ¬(i ↔ j)) :
    ¬((test «rav-ashi» m ↔ i) ∧ (test «rav-ashi» m ↔ j)) := by
  simp [test] at * <;> grind

end Talmud.OvenExplanations
