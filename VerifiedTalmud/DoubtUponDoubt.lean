import VerifiedTalmud.Catalog

namespace Talmud.DoubtUponDoubt
open Catalog
set_option autoImplicit false

def retro (s d t : Prop) := ((s ∧ d → ¬t))

theorem limits (s d t : Prop) (x : retro s d t) (k : t) : (s → ¬d) ∧ (d → ¬s) := by
  unfold retro at *
  grind

theorem scope (s d : Prop) : (retro s d True ↔ ¬s ∨ ¬d) ∧ retro s d False := by
  unfold retro at *
  grind

end Talmud.DoubtUponDoubt
