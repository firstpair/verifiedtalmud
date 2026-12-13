import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:1:9. The question of compensation for false seclusion testimony invokes Samuel’s limit on analogy between witness cases.
MODEL: Compare a hypothetical transfer rule with a demand for independent grounds. Model inferential support only and leave payment unresolved.
-/
namespace Talmud.WitnessCompensationGap
open Catalog

def test (v : Person) (allowTransfer analogous independent : Prop) := v=«shmuel-(amora)» ∧ (independent ∨ allowTransfer ∧ analogous)

theorem criterion (a i : Prop) :
    test «shmuel-(amora)» True a i ∧ ¬test «shmuel-(amora)» False a i ↔ a ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (a i : Prop) :
    (∀ x, test «shmuel-(amora)» x a i) ↔ i := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h x
    simp [test,h]

end Talmud.WitnessCompensationGap
