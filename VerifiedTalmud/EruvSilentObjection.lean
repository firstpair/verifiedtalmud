import VerifiedTalmud.Catalog

namespace Talmud.EruvSilentObjection
open Catalog
set_option autoImplicit false

def effective (p : Person) (a o : Prop) := p=«rabbah-b-nachmani» ∧ (¬a ∨ ¬o)

theorem protest (a o : Prop) : (¬effective «rabbah-b-nachmani» a o ↔ a ∧ o) ∧ effective «rabbah-b-nachmani» a False := by
  unfold effective at *
  grind

theorem difference (o : Prop) : (effective «rabbah-b-nachmani» False o ∧ ¬effective «rabbah-b-nachmani» True o) ↔ o := by
  unfold effective at *
  grind

end Talmud.EruvSilentObjection
