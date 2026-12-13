import VerifiedTalmud.Catalog

namespace Talmud.ConsentSource
open Catalog
set_option autoImplicit false

def contrast (p : Person) (o c a : Prop) := p=«shmuel-(amora)» ∧ ((a ↔ (o → c)))

theorem difference (o c a : Prop) (h : contrast «shmuel-(amora)» o c a) : (a ∧ ¬c) ↔ (¬o ∧ ¬c) := by
  unfold contrast at *
  grind

theorem voluntary (o : Prop) : contrast «shmuel-(amora)» o True True ∧ ¬contrast «shmuel-(amora)» o True False := by
  unfold contrast at *
  grind

end Talmud.ConsentSource
