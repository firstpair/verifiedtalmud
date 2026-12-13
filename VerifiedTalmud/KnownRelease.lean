import VerifiedTalmud.Catalog

namespace Talmud.KnownRelease
open Catalog
set_option autoImplicit false

def remarry (p : Person) (k c r : Prop) := p=«rabbi-yudan» ∧ ((r → k ∨ c))

theorem uncertainty (k c : Prop) (a : ¬k) (b : ¬c) : ¬remarry «rabbi-yudan» k c True := by
  unfold remarry at *
  grind

theorem remaining (k c : Prop) (h : remarry «rabbi-yudan» k c True) (x : ¬k) : c ∧ ¬remarry «rabbi-yudan» k False True := by
  unfold remarry at *
  grind

end Talmud.KnownRelease
