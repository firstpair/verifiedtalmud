import VerifiedTalmud.Catalog

namespace Talmud.CancellationTiming
open Catalog
set_option autoImplicit false

def comparison (p : Person) (f m c : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((c → f ∧ ¬m))

theorem objection (f m c : Prop) (x : comparison «rabbi-shimon-b-lakish» f m c) (q : ¬f ∨ m) : ¬c ∧ (f → m) := by
  unfold comparison at *
  grind

theorem revised (f m : Prop) : (comparison «rabbi-shimon-b-lakish» f m True ∧ comparison «rabbi-shimon-b-lakish» f m False) ↔ f ∧ ¬m := by
  unfold comparison at *
  grind

end Talmud.CancellationTiming
