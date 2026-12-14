import VerifiedTalmud.Catalog

namespace Talmud.HolinessOfTheMaster
open Catalog
set_option autoImplicit false

def contrast (p : Person) (m d : Prop) := p=«rabbi-yonah» ∧ (m ∧ ¬d)

theorem transfer (m d : Prop) (x : contrast «rabbi-yonah» m d) : ¬(m → d) ∧ (m ∨ d) := by
  unfold contrast at *
  grind

theorem insufficient : ¬(∀ m d : Prop, m → contrast «rabbi-yonah» m d) := by
 intro h
 have t := h True True trivial
 simp [contrast] at t

end Talmud.HolinessOfTheMaster
