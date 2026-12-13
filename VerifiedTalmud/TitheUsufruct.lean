import VerifiedTalmud.Catalog

namespace Talmud.TitheUsufruct
open Catalog
set_option autoImplicit false

def concession (p : Person) (t u : Prop) := p=«rabbi-meir» ∧ (t ∧ u)

theorem separation (t u : Prop) (x : concession «rabbi-meir» t u) : ¬(u → ¬t) ∧ ¬(t → ¬u) := by
  unfold concession at *
  grind

theorem bridge (t u b : Prop) (x : concession «rabbi-meir» t u) (k : b → ¬t) : ¬b ∧ ¬(u → b) := by
  unfold concession at *
  grind

end Talmud.TitheUsufruct
