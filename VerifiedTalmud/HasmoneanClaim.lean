import VerifiedTalmud.Catalog

namespace Talmud.HasmoneanClaim
open Catalog
set_option autoImplicit false

def claim (p : Person) (c s : Prop) := p=«shmuel-(amora)» ∧ (c → s)

theorem objection (c s : Prop) (h : claim «shmuel-(amora)» c s) (x : c) : s ∧ ¬(c → ¬s) := by
  unfold claim at *
  grind

theorem limits : claim «shmuel-(amora)» False True ∧ claim «shmuel-(amora)» False False ∧ ¬claim «shmuel-(amora)» True False := by
  unfold claim at *
  grind

end Talmud.HasmoneanClaim
