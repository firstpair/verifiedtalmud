import VerifiedTalmud.Catalog

namespace Talmud.WaivedProtection
open Catalog
set_option autoImplicit false

def protection (p : Person) (f w : Prop) := p=«rava» ∧ f ∧ ¬w

theorem waiver (f : Prop) : protection «rava» f False ∧ ¬protection «rava» f True ↔ f := by
  unfold protection at *
  grind

theorem distinguish (f w : Prop) (x : ¬protection «rava» f w) : protection «rava» f False ↔ w ∧ f := by
  unfold protection at *
  grind

end Talmud.WaivedProtection
