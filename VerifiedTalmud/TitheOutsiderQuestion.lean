import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 85b:11-13. Shmuel explains the denial of first tithe through Meir’s bar on outsiders. The objection supposes outsiders may partake.
MODEL: Test tithe eligibility alone where a pending relationship confers no new status but blocks prior entitlement. Assume the broader permission in the objection.
-/
namespace Talmud.TitheOutsiderQuestion
open Catalog

def test (v : Person) (authority : Person) (broad prior blocked : Prop) := v=«shmuel-(amora)» ∧ authority=«rabbi-meir» ∧ (broad ∨ prior ∧ ¬blocked)

theorem criterion (p b : Prop) :
    test «shmuel-(amora)» «rabbi-meir» True p b ∧ ¬test «shmuel-(amora)» «rabbi-meir» False p b ↔ ¬p ∨ b := by
  simp [test,«shmuel-(amora)»,«rabbi-meir»] at * <;> grind

theorem boundary (p : Prop) :
    test «shmuel-(amora)» «rabbi-meir» False p False ∧ ¬test «shmuel-(amora)» «rabbi-meir» False p True ↔ p := by
  simp [test,«shmuel-(amora)»,«rabbi-meir»] at * <;> grind

end Talmud.TitheOutsiderQuestion
