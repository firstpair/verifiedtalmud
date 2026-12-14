import VerifiedTalmud.Catalog

namespace Talmud.EnrollmentOrder
open Catalog
set_option autoImplicit false

def eatFrom (p : Person) (k l : Nat) (g : Prop) := p=«rabbi-chiyya» ∧ ((g ∧ k<l) ∨ (¬g ∧ l<k))

theorem exclusive (k l : Nat) : (eatFrom «rabbi-chiyya» k l True ∨ eatFrom «rabbi-chiyya» k l False) ↔ k≠l := by
  unfold eatFrom at *
  grind

theorem shift (k l d : Nat) (g : Prop) (x : eatFrom «rabbi-chiyya» k l g) : eatFrom «rabbi-chiyya» (k+d) (l+d) g ∧ ¬eatFrom «rabbi-chiyya» l k g := by
  unfold eatFrom at *
  grind

end Talmud.EnrollmentOrder
