import VerifiedTalmud.Catalog

namespace Talmud.TitheSeverityReversal
open Catalog
set_option autoImplicit false

def challenge (p : Person) (i b t : Prop) := p=«rebbi-abba-b-rebbi-mamal» ∧ ((i → b) ∧ (b → t))

theorem warning (i b t : Prop) (x : challenge «rebbi-abba-b-rebbi-mamal» i b t) (h : i) : t ∧ ¬(b → ¬t) := by
  unfold challenge at *
  grind

theorem constraint (i b t : Prop) (x : challenge «rebbi-abba-b-rebbi-mamal» i b t) (h : ¬t) : ¬i ∧ ¬b := by
  unfold challenge at *
  grind

end Talmud.TitheSeverityReversal
