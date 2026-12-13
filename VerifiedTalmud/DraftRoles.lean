import VerifiedTalmud.Catalog

namespace Talmud.DraftRoles
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 2:5:1–2.
MODELING: Test supervision and reservation of the essential text as distinct safeguards for the exceptional writers. Do not treat either as a full validity rule. -/

def safeguard (p : Person) watch (reserve : Prop) :=
 (p=«rav-huna» ∧ (watch)) ∨ (p=«shmuel-(amora)» ∧ (reserve))

theorem contrast watch (reserve : Prop) : ¬(safeguard «rav-huna» watch reserve ↔ safeguard «shmuel-(amora)» watch reserve) ↔ ¬(watch ↔ reserve) := by
  have ne : «rav-huna» ≠ «shmuel-(amora)» := by decide
  unfold safeguard; grind

theorem intersection watch (reserve : Prop) : safeguard «shmuel-(amora)» watch reserve ∧ ¬safeguard «rav-huna» watch reserve ↔ reserve ∧ ¬watch := by
  have ne : «rav-huna» ≠ «shmuel-(amora)» := by decide
  unfold safeguard; grind

end Talmud.DraftRoles
