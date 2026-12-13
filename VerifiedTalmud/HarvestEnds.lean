import VerifiedTalmud.Catalog

namespace Talmud.HarvestEnds
open Catalog
set_option autoImplicit false

def learn (p : Person) (a b c d : Prop) := p=«rabbi-yonah» ∧ ((a → b) ∧ (d → c))

theorem transfer (a b c d : Prop) (h : learn «rabbi-yonah» a b c d) (s : a ∧ d) : b ∧ c := by
  unfold learn at *
  grind

theorem asymmetry : learn «rabbi-yonah» True True True False ∧ learn «rabbi-yonah» False True True True := by
  unfold learn at *
  grind

end Talmud.HarvestEnds
