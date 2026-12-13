import VerifiedTalmud.Catalog

namespace Talmud.DrivingException
open Catalog
set_option autoImplicit false

def linked (p : Person) (i s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i → s) ∧ ¬s

theorem infer (i s : Prop) (h : linked «rabbi-yochanan-b-napacha» i s) : ¬i ∧ ¬(i ∨ s) := by
  unfold linked at *
  grind

theorem reverse (i s : Prop) (x : s) : ¬linked «rabbi-yochanan-b-napacha» i s ∧ (i → s) := by
  unfold linked at *
  grind

end Talmud.DrivingException
