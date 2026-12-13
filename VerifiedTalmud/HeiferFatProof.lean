import VerifiedTalmud.Catalog

namespace Talmud.HeiferFatProof
open Catalog
set_option autoImplicit false

def requiresText (p : Person) (b s d : Prop) := p=«rav-dimi» ∧ (d ∧ ¬b ∧ ¬s)

theorem residue (b s d : Prop) (one : b ∨ s ∨ d) : (requiresText «rav-dimi» b s d ↔ ¬(b ∨ s)) := by
  unfold requiresText at *
  grind

theorem relocate (b s d : Prop) (x : requiresText «rav-dimi» b s d) (a : Prop) (e : requiresText «rav-dimi» b s d → a) : a ∧ ¬(a → b ∨ s) := by
  unfold requiresText at *
  grind

end Talmud.HeiferFatProof
