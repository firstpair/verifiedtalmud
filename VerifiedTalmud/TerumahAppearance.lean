import VerifiedTalmud.Catalog

namespace Talmud.TerumahAppearance
open Catalog
set_option autoImplicit false

def options (p : Person) (e b r w : Prop) := p=«rebbi-abba-b-zavida» ∧ ((e ∨ b ∨ r ∨ w) ∧ ¬e ∧ ¬b ∧ ¬r)

theorem wait (e b r w : Prop) (h : options «rebbi-abba-b-zavida» e b r w) : w ∧ ¬(b ∨ r) := by
  unfold options at *
  grind

theorem withoutDelay (e b r : Prop) : ¬options «rebbi-abba-b-zavida» e b r False ∧ options «rebbi-abba-b-zavida» False False False True := by
  unfold options at *
  grind

end Talmud.TerumahAppearance
