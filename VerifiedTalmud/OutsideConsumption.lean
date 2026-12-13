import VerifiedTalmud.Catalog

namespace Talmud.OutsideConsumption
open Catalog
set_option autoImplicit false

def effect (p : Person) (m e : Prop) := p=«rabbi-akiva» ∧ (¬m ∧ ¬e)

theorem counter (m e : Prop) (h : effect «rabbi-akiva» m e) : ¬(¬m → e) ∧ ¬(¬e → m) := by
  unfold effect at *
  grind

theorem scope (m e : Prop) (h : effect «rabbi-akiva» m e) (f : Prop) (x : f → e) : ¬f ∧ ¬(¬m → f) := by
  unfold effect at *
  grind

end Talmud.OutsideConsumption
