import VerifiedTalmud.Catalog

namespace Talmud.PositiveGuard
open Catalog
set_option autoImplicit false

def context (p : Person) (n u : Prop) := p=«rabbi-akiva» ∧ ((n → u) ∧ (¬n → ¬u))

theorem contrast (n u v : Prop) (a : context «rabbi-akiva» n u) (b : context «rabbi-akiva» (¬n) v) : (u ↔ ¬v) ∧ ¬(u ∧ v) := by
  unfold context at *
  grind

theorem limit (n u : Prop) (a : context «rabbi-akiva» n u) : ((u ∧ context «rabbi-akiva» n True) ↔ n) ∧ (¬u ↔ ¬n) := by
  unfold context at *
  grind

end Talmud.PositiveGuard
