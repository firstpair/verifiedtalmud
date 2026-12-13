import VerifiedTalmud.Catalog

namespace Talmud.SeparationGloss
open Catalog
set_option autoImplicit false

def readings (p : Person) (f m a : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((f → m) ∧ (a ↔ f))

theorem contrast (f m a : Prop) (x : readings «rabbi-shimon-b-lakish» f m a) : (m ∧ ¬a ↔ m ∧ ¬f) ∧ (a → m) := by
  unfold readings at *
  grind

theorem choice (f m a : Prop) (x : readings «rabbi-shimon-b-lakish» f m a) : ((a ↔ m) ↔ (m → f)) := by
  unfold readings at *
  grind

end Talmud.SeparationGloss
