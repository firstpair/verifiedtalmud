import VerifiedTalmud.Catalog

namespace Talmud.HasaAftermath
open Catalog
set_option autoImplicit false

def aftermath (p : Person) (r a : Prop) := p=«rav-ashi» ∧ ((r → a) ∧ (¬r → ¬a))

theorem contrast (a b : Prop) (h : aftermath «rav-ashi» False a) (k : aftermath «rav-ashi» True b) : ¬(b → a) ∧ (a → b) := by
  unfold aftermath at *
  grind

theorem distinguish (r a : Prop) (x : aftermath «rav-ashi» r a) : (a ↔ r) ∧ ¬aftermath «rav-ashi» (¬r) a := by
  unfold aftermath at *
  by_cases b : r <;> simp [b] at * <;> grind

end Talmud.HasaAftermath
