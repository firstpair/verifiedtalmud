import VerifiedTalmud.Catalog

namespace Talmud.LeavenRoom
open Catalog
set_option autoImplicit false

def cases (p : Person) (d r f x : Prop) := p=«rabbi-yonah» ∧ ((d ∧ ¬r ∧ f → x))

theorem breach (d r f : Prop) : (¬cases «rabbi-yonah» d r f False) ↔ d ∧ ¬r ∧ f := by
  unfold cases at *
  grind

theorem distinction (d r f : Prop) (h : d ∧ ¬r) : (cases «rabbi-yonah» d r f True ∧ cases «rabbi-yonah» d r f False) ↔ ¬f := by
  unfold cases at *
  grind

end Talmud.LeavenRoom
