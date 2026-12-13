import VerifiedTalmud.Catalog

namespace Talmud.SolomonException
open Catalog
set_option autoImplicit false

def exampleFits (p : Person) (t s e : Prop) := p=«king-solomon» ∧ (s ∧ (e → ¬s ∧ ¬t))

theorem son (t s e : Prop) (x : exampleFits «king-solomon» t s e) : ¬e ∧ exampleFits «king-solomon» (¬t) s e := by
  unfold exampleFits at *
  grind

theorem independent (t s e : Prop) (x : exampleFits «king-solomon» t s e) : (¬(e ↔ ¬t)) ↔ ¬t := by
  unfold exampleFits at *
  grind

end Talmud.SolomonException
