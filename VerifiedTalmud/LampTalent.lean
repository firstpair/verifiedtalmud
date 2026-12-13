import VerifiedTalmud.Catalog

namespace Talmud.LampTalent
open Catalog
set_option autoImplicit false

def charge (p : Person) (t f l : Nat) (i : Prop) := p=«rabbi-nehemiyah» ∧ (0<l ∧ ((i ∧ t=f+l) ∨ (¬i ∧ t=f)))

theorem conflict (t f l : Nat) (x : charge «rabbi-nehemiyah» t f l True) : ¬charge «rabbi-nehemiyah» t f l False ∧ f<t := by
  unfold charge at *
  grind

theorem difference (t f l g : Nat) (x : charge «rabbi-nehemiyah» t f l True) (y : charge «rabbi-nehemiyah» t g l False) : g-f=l ∧ g>f := by
  unfold charge at *
  grind

end Talmud.LampTalent
