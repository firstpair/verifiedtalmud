import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 70a:11. Shmuel links the disqualification alleged against another to the accuser’s own defect.
MODEL: Treat the claim as an attributed maxim, not a test of any person’s actual descent. Compare the specific allegation with an unspecified defect in a two-category model.
-/
namespace Talmud.ImputationSpecificity
open Catalog

def test (v : Person) (a b : Prop) := v=«shmuel-(amora)» ∧ (a → b)

theorem criterion (a b c : Prop) :
    ((a → b ∨ c) ∧ ¬test «shmuel-(amora)» a b) ↔ a ∧ ¬b ∧ c := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) :
    (test «shmuel-(amora)» a b ∧ test «shmuel-(amora)» a c) ↔ (a → b ∧ c) := by
  simp [test] at * <;> grind

end Talmud.ImputationSpecificity
