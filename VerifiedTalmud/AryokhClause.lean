import VerifiedTalmud.Catalog

namespace Talmud.AryokhClause
open Catalog
set_option autoImplicit false

/- The cloth permission is common ground. Model the additional
   basket clause by none (not reported), some true, or some false. -/
def agrees (p : Person) (basket : Option Bool) :=
  match basket with
  | none => True
  | some b => b = decide (p = «rav»)

theorem distinguishes (b : Option Bool) :
    agrees «shmuel-(amora)» b ∧ ¬agrees «rav» b ↔ b = some false := by
  cases b with
  | none => simp [agrees]
  | some x =>
    cases x <;> simp [agrees,show «shmuel-(amora)» ≠ «rav» by decide]

theorem ambiguous (b : Option Bool) :
    agrees «shmuel-(amora)» b ∧ agrees «rav» b ↔ b = none := by
  cases b with
  | none => simp [agrees]
  | some x =>
    cases x <;> simp [agrees,show «shmuel-(amora)» ≠ «rav» by decide]

end Talmud.AryokhClause
