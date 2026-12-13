import VerifiedTalmud.Catalog

namespace Talmud.DistantTestimony
open Catalog
set_option autoImplicit false

def challenge (p : Person) (w c f : Prop) := p=«abaye» ∧ ((w ∧ c → f))

theorem condition (w c f : Prop) (h : challenge «abaye» w c f) (x : w) (y : ¬f) : ¬c := by
  unfold challenge at *
  grind

theorem scope : challenge «abaye» True False False ∧ challenge «abaye» True False True := by
  unfold challenge at *
  grind

end Talmud.DistantTestimony
