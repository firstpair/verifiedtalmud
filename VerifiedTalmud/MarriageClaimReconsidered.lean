import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:6:2. Rabbi Jeremiah retracts an argument that the claim cannot arise under Rabban Gamliel and Rabbi Eliezer.
MODEL: Compare silence and the specified contrary account among possible replies. No general presumption about other speech.
-/
namespace Talmud.MarriageClaimReconsidered
open Catalog

def test (v : Person) (s a : Prop) := v=«rabbi-yirmeyah» ∧ (¬s ∨ s ∧ a)

theorem criterion (s a : Prop) :
    test «rabbi-yirmeyah» s a ∧ s ↔ s ∧ a := by
  simp [test] at * <;> grind

theorem boundary (s a : Prop) :
    (test «rabbi-yirmeyah» s a ↔ test «rabbi-yirmeyah» (¬s) a) ↔ a := by
  simp [test] at * <;> grind

end Talmud.MarriageClaimReconsidered
