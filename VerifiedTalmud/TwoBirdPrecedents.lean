import VerifiedTalmud.Catalog

namespace Talmud.TwoBirdPrecedents
open Catalog
set_option autoImplicit false

def extendsPair (p s : Prop) := (p ∧ ¬s)

theorem objection (p s : Prop) (x : p) : (¬extendsPair p s ↔ s) ∧ ¬extendsPair p True := by
  unfold extendsPair at *
  grind

theorem insufficient : ¬extendsPair True True ∧ ¬extendsPair False False := by
  unfold extendsPair at *
  grind

end Talmud.TwoBirdPrecedents
