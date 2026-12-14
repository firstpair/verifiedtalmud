import VerifiedTalmud.Catalog

namespace Talmud.WallDebrisRoutes
open Catalog
set_option autoImplicit false

def path (p : Person) (c t u : Prop) := p=«rabbi-akiva» ∧ ((c → u) ∧ (t → u))

theorem independent (c t u : Prop) (x : path «rabbi-akiva» c t u) (h : c ∧ ¬t) : u ∧ ¬(u → t) ∧ ¬(c → t) := by
  unfold path at *
  grind

theorem inconclusive (c t : Prop) (h : ¬c ∧ ¬t) : path «rabbi-akiva» c t False ∧ path «rabbi-akiva» c t True ∧ ¬(path «rabbi-akiva» True t False) := by
  unfold path at *
  grind

end Talmud.WallDebrisRoutes
