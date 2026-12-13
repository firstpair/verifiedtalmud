import VerifiedTalmud.Catalog

namespace Talmud.CompelledRelease
open Catalog
set_option autoImplicit false

def force (p : Person) (d : Nat) (f c : Prop) := p=«shmuel-(amora)» ∧ ((f → c) ∧ (c ↔ 30<d))

theorem boundary (d : Nat) (f c : Prop) (x : force «shmuel-(amora)» d f c) (y : f) : d≥31 ∧ c := by
  unfold force at *
  grind

theorem silence (d : Nat) : (force «shmuel-(amora)» d True True ∧ force «shmuel-(amora)» d False True) ↔ 30<d := by
  unfold force at *
  grind

end Talmud.CompelledRelease
