import VerifiedTalmud.Catalog

namespace Talmud.SabbathExtraEffort
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a d u v : Prop) := p=«rabbah-b-nachmani» ∧ ((u ↔ a) ∧ (v ↔ a ∧ ¬d))

theorem objection (a d u v : Prop) (x : transfer «rabbah-b-nachmani» a d u v) : (u ∧ ¬v ↔ a ∧ d) ∧ (v → u) := by
  unfold transfer at *
  grind

theorem no_proof (a u : Prop) (x : transfer «rabbah-b-nachmani» a False u True) : transfer «rabbah-b-nachmani» a True u False ∧ u := by
  unfold transfer at *
  grind

end Talmud.SabbathExtraEffort
