import VerifiedTalmud.Catalog

namespace Talmud.InheritancePossession
open Catalog
set_option autoImplicit false

def claim (p : Person) (f t r : Prop) := p=«shmuel-(amora)» ∧ ((r ↔ f) ∧ (t → ¬f))

theorem seizure (f t r : Prop) (x : claim «shmuel-(amora)» f t r) (h : t) : ¬r ∧ claim «shmuel-(amora)» f False r ∧ ¬claim «shmuel-(amora)» True t r := by
  unfold claim at *
  grind

theorem contrast (f t : Prop) : (claim «shmuel-(amora)» f t False ∧ ¬(t → False)) ↔ t ∧ ¬f := by
  unfold claim at *
  grind

end Talmud.InheritancePossession
