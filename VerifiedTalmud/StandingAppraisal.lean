import VerifiedTalmud.Catalog

namespace Talmud.StandingAppraisal
open Catalog
set_option autoImplicit false

def redeem (p : Person) (r b : Prop) := p=«shimon-bar-yochai» ∧ (r ∨ b)

theorem difference (r b : Prop) : redeem «shimon-bar-yochai» r b ∧ ¬r ↔ b ∧ ¬r := by
  unfold redeem at *
  grind

theorem diagnose (r b : Prop) (a : redeem «shimon-bar-yochai» r b) (k : ¬(r ∧ b)) : (r ↔ ¬b) ∧ (b ↔ ¬r) := by
  unfold redeem at *
  grind

end Talmud.StandingAppraisal
