import VerifiedTalmud.Catalog

namespace Talmud.BowlContact
open Catalog
set_option autoImplicit false

def transfer (p : Person) (f c i : Prop) := p=«rav-pappa» ∧ ((i ↔ ¬f ∧ ¬c))

theorem season (c i j : Prop) (x : transfer «rav-pappa» False c i) (y : transfer «rav-pappa» True c j) : (i ∧ ¬j) ↔ ¬c := by
  unfold transfer at *
  grind

theorem diagnosis (f c i : Prop) (x : transfer «rav-pappa» f c i) : ¬i ↔ (f ∨ c) := by
  unfold transfer at *
  grind

end Talmud.BowlContact
