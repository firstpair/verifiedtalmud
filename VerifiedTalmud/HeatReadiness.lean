import VerifiedTalmud.Catalog

namespace Talmud.HeatReadiness
open Catalog
set_option autoImplicit false

def status (p : Person) (r f e n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((e → r) ∧ (f → n))

theorem gap (r f e n : Prop) (x : status «rabbi-yochanan-b-napacha» r f e n) (y : ¬r) (z : f) : n ∧ ¬e := by
  unfold status at *
  grind

theorem reverseTest (r f e n : Prop) (x : status «rabbi-yochanan-b-napacha» r f e n) (y : e) (z : ¬n) : r ∧ ¬f := by
  unfold status at *
  grind

end Talmud.HeatReadiness
