import VerifiedTalmud.Catalog

namespace Talmud.RedCowMotion
open Catalog
set_option autoImplicit false

def motion (p : Person) (c i : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((c → i) ∧ (¬c → ¬i))

theorem contexts (a b : Prop) (h : motion «rabbi-shimon-b-lakish» False a) (k : motion «rabbi-shimon-b-lakish» True b) : ¬(b → a) ∧ (a ↔ ¬b) := by
  unfold motion at *
  grind

theorem identify (c i : Prop) (h : motion «rabbi-shimon-b-lakish» c i) : motion «rabbi-shimon-b-lakish» (¬c) (¬i) ∧ ¬motion «rabbi-shimon-b-lakish» (¬c) i := by
  unfold motion at *
  by_cases b : c <;> simp [b] at * <;> grind

end Talmud.RedCowMotion
