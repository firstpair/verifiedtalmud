import VerifiedTalmud.Catalog

namespace Talmud.FormedException
open Catalog
set_option autoImplicit false

def ordinary (p : Person) (f d o : Prop) := p=«shmuel-(amora)» ∧ (¬o ∨ f ∧ ¬d)

theorem full (f d o : Prop) (x : f) (y : d) : ordinary «shmuel-(amora)» f d o ↔ ¬o := by
  unfold ordinary at *
  grind

theorem contrast (f d : Prop) : (ordinary «shmuel-(amora)» f d False ∧ ¬ordinary «shmuel-(amora)» f d True) ↔ ¬f ∨ d := by
  unfold ordinary at *
  grind

end Talmud.FormedException
