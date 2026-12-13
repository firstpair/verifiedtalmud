import VerifiedTalmud.Catalog

namespace Talmud.ConnectedBells
open Catalog
set_option autoImplicit false

def connected (p : Person) (u i r : Prop) := p=«rabbah-b-nachmani» ∧ ((u ∨ i) ∧ ¬(u ∧ ¬r))

theorem distinguish (u : Prop) : connected «rabbah-b-nachmani» u True True ∧ ¬connected «rabbah-b-nachmani» u False False := by
  unfold connected at *
  grind

theorem decree (u i r : Prop) : connected «rabbah-b-nachmani» u i r ↔ (u ∧ r ∨ ¬u ∧ i) := by
  unfold connected at *
  grind

end Talmud.ConnectedBells
