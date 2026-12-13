import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 3:1:4. Rabbi Ammi’s attribution to Rabbi Tarfon involves insistence. Rabbi Abba’s inclusive attribution assumes noninsistence.
MODEL: Compare which interpretations fit a proposed case and attribution. The two textual variants are evidence, not asserted facts.
-/
namespace Talmud.InsistenceInVows
open Catalog

def test (v : Person) (insist exclusive : Prop) := v=«rabbi-ammi» ∧ insist ∧ exclusive ∨ v=«rabbi-abba» ∧ ¬insist ∧ ¬exclusive

theorem criterion (i e : Prop) :
    test «rabbi-ammi» i e ∨ test «rabbi-abba» i e ↔ (i ↔ e) := by
  simp [test,«rabbi-ammi»,«rabbi-abba»] at * <;> grind

theorem boundary (i e : Prop) :
    ¬test «rabbi-ammi» i e ∧ ¬test «rabbi-abba» i e ↔ test «rabbi-ammi» i (¬e) ∨ test «rabbi-abba» i (¬e) := by
  simp [test,«rabbi-ammi»,«rabbi-abba»] at * <;> grind

end Talmud.InsistenceInVows
