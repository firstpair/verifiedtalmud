import VerifiedTalmud.Catalog

namespace Talmud.BudAppraisal
open Catalog
set_option autoImplicit false

def appraisal (p : Person) (b : Prop) (v m s : Nat) := p=«ravina-(i)» ∧ ((b ∧ s=m) ∨ (¬b ∧ s=v))

theorem split (v m : Nat) : (appraisal «ravina-(i)» True v m m ∧ ¬appraisal «ravina-(i)» False v m m) ↔ v≠m := by
  unfold appraisal at *
  grind

theorem loss (v m s : Nat) (x : appraisal «ravina-(i)» True v m s) (y : v<m) : 0<s-v ∧ s-v=m-v := by
  unfold appraisal at *
  grind

end Talmud.BudAppraisal
