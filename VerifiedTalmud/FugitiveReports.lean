import VerifiedTalmud.Catalog

namespace Talmud.FugitiveReports
open Catalog
set_option autoImplicit false

def report (p : Person) (v a : Prop) := p=«rav» ∧ (a ↔ v) ∨ p=«shmuel-(amora)» ∧ a

theorem contrast (v a : Prop) : report «shmuel-(amora)» v a ∧ ¬report «rav» v a ↔ a ∧ ¬v := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold report at *
  grind

theorem robust (p : Person) (a : Prop) : report p True a ∧ report p False a ↔ p=«shmuel-(amora)» ∧ a := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold report at *
  grind

end Talmud.FugitiveReports
