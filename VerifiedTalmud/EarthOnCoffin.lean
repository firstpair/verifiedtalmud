import VerifiedTalmud.Catalog

namespace Talmud.EarthOnCoffin
open Catalog
set_option autoImplicit false

def answer (p : Person) (a e b : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((a → e) ∧ (e → b))

theorem arrival (a e b : Prop) (x : answer «rabbi-elazar-b-pedat» a e b) (h : a) : b ∧ ¬(a → ¬b) := by
  unfold answer at *
  grind

theorem counter (a e : Prop) (h : a) : ¬answer «rabbi-elazar-b-pedat» a e False ∧ (¬(a → e) ↔ (e → False)) := by
  unfold answer at *
  grind

end Talmud.EarthOnCoffin
