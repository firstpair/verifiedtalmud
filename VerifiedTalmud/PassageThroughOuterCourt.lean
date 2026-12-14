import VerifiedTalmud.Catalog

namespace Talmud.PassageThroughOuterCourt
open Catalog
set_option autoImplicit false

def argument (p : Person) (f o t : Prop) := p=«rabbi-akiva» ∧ ((f → o) ∧ (t → ¬o))

theorem redundancy (f o t : Prop) (x : argument «rabbi-akiva» f o t) (h : f) : o ∧ ¬t := by
  unfold argument at *
  grind

theorem challenge (f o t : Prop) (x : argument «rabbi-akiva» f o t) (h : t) : ¬f ∧ ¬o := by
  unfold argument at *
  grind

end Talmud.PassageThroughOuterCourt
