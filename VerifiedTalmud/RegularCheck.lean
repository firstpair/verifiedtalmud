import VerifiedTalmud.Catalog

namespace Talmud.RegularCheck
open Catalog
set_option autoImplicit false

def check (p : Person) (r a : Prop) := p=«shmuel-(amora)» ∧ ¬r ∨ a

theorem difference (r : Prop) : check «shmuel-(amora)» r True ∧ ¬check «shmuel-(amora)» r False ↔ r := by
  unfold check at *
  grind

theorem contrast (a : Prop) : check «shmuel-(amora)» False a ∧ ¬check «shmuel-(amora)» True a ↔ ¬a := by
  unfold check at *
  grind

end Talmud.RegularCheck
