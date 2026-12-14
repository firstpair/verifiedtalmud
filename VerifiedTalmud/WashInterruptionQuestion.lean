import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:2:7. Rabbi Jacob bar Aha’s second washing prompts Rabbi Shmuel bar Isaac’s objection.
MODEL: Treat a repeated wash as required after an interruption. Contrast permission to pause with permission to omit washing entirely.
-/
namespace Talmud.WashInterruptionQuestion
open Catalog

def test (v w : Person) (i p r : Prop) := v=«rabbi-yaakov-b-acha» ∧ w=«rabbi-shmuel-b-yitzhak» ∧ ((i → p) ∧ (i → r))

theorem criterion (i p r : Prop) (h : test «rabbi-yaakov-b-acha» «rabbi-shmuel-b-yitzhak» i p r) (q : i) :
    p ∧ r ∧ ¬test «rabbi-yaakov-b-acha» «rabbi-shmuel-b-yitzhak» i p False := by
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

theorem boundary (p r : Prop) :
    test «rabbi-yaakov-b-acha» «rabbi-shmuel-b-yitzhak» True p r ∨ test «rabbi-yaakov-b-acha» «rabbi-shmuel-b-yitzhak» True p (¬r) ↔ p := by
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

end Talmud.WashInterruptionQuestion
