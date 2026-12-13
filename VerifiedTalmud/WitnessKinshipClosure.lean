import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:9:9-11. The discussion derives restrictions between participants by analogy between witnesses and judges.
MODEL: Test the stated exclusions for kinship between witnesses, between judges, across those groups and between witnesses and the party. This is not an exhaustive test of admissibility.
-/
namespace Talmud.WitnessKinshipClosure
open Catalog

def test (w j c p : Prop) := ¬w ∧ ¬j ∧ ¬c ∧ ¬p

theorem criterion (w j c p : Prop) :
    (test w j False False ∧ ¬test w j c p) ↔ ¬w ∧ ¬j ∧ (c ∨ p) := by
  simp [test] at * <;> grind

theorem boundary (w j c p : Prop) :
    (test w j c p ↔ test j w c p) ∧ (test w j c p ↔ test w j c False ∧ test w j False p) := by
  simp [test] at * <;> grind

end Talmud.WitnessKinshipClosure
