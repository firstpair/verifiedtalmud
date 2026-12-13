import VerifiedTalmud.Catalog

namespace Talmud.WrittenClause
open Catalog
set_option autoImplicit false

def wording (p : Person) (w v : Prop) := p=«rav-ashi» ∧ (w → v)

theorem oral (w v : Prop) (x : wording «rav-ashi» w v) (y : w) : v ∧ ¬ wording «rav-ashi» w (¬v) := by
  unfold wording at *
  grind

theorem counterexample (w v : Prop) (x : wording «rav-ashi» w v) (y : w) (d : Prop) (a : ¬d) : ¬(w → d) ∧ ¬(v → d) := by
  unfold wording at *
  grind

end Talmud.WrittenClause
