import VerifiedTalmud.Catalog

namespace Talmud.FutureRent
open Catalog
set_option autoImplicit false

def account (p : Person) (h f r : Prop) := p=«rabbi-meir» ∧ (¬h ∧ (r → f))

theorem requirement (h f r : Prop) (x : account «rabbi-meir» h f r) (a : r) : f ∧ ¬h ∧ ¬(f → h) := by
  unfold account at *
  grind

theorem limited (h f : Prop) : (account «rabbi-meir» h f False ∧ account «rabbi-meir» h f True) ↔ ¬h ∧ f := by
  unfold account at *
  grind

end Talmud.FutureRent
