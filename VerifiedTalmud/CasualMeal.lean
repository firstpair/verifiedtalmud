import VerifiedTalmud.Catalog

namespace Talmud.CasualMeal
open Catalog
set_option autoImplicit false

def practice (p : Person) (r t : Prop) := p=«shimon-bar-yochai» ∧ (r → t)

theorem contrast (t : Prop) : (practice «shimon-bar-yochai» False t ∧ ¬ practice «shimon-bar-yochai» True t) ↔ ¬t := by
  unfold practice at *
  grind

theorem limits (r t : Prop) (x : practice «shimon-bar-yochai» r t) (y : ¬t) : ¬r ∧ practice «shimon-bar-yochai» r True ∧ ¬ practice «shimon-bar-yochai» (¬r) t := by
  unfold practice at *
  grind

end Talmud.CasualMeal
