import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 56b:14. Rabbi Zeira groups pumpkin, palm heart, wax and reed as favorable. A separate teaching reserves the pumpkin for one who fully fears Heaven.
MODEL: Combine the statements as constraints on a reported dream, grouping the other three signs together. This tests implications of the teachings only.
-/
namespace Talmud.PumpkinDreamInference
open Catalog

def test (v : Person) (pumpkin other favorable fear : Prop) := v=«rav-zera» ∧ (pumpkin ∨ other → favorable) ∧ (pumpkin → fear)

theorem criterion (p o f : Prop) :
    test «rav-zera» p o f False ↔ ¬p ∧ (o → f) := by
  simp [test] at * <;> grind

theorem boundary (p o : Prop) :
    test «rav-zera» p o True False ∧ ¬test «rav-zera» p o False False ↔ o ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.PumpkinDreamInference
