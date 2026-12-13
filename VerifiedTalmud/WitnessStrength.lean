import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 28a:20-21. Rabbi Shimon proposes an inference from a blemished animal to the more restricted case.
MODEL: Compare one-witness exclusion from offering under an assumed monotonicity bridge from the two-witness food restriction. The bridge remains a premise.
-/
namespace Talmud.WitnessStrength
open Catalog

def test (v : Person) (weak strong : Prop) := v=«shimon-bar-yochai» ∧ (weak → strong)

theorem gap (w s : Prop) :
    ¬test «shimon-bar-yochai» w s ↔ w ∧ ¬s := by
  simp [test] at * <;> grind

theorem strict (w s : Prop)  :
    ¬test «shimon-bar-yochai» s w ↔ s ∧ ¬w := by
  simp [test] at * <;> grind

end Talmud.WitnessStrength
