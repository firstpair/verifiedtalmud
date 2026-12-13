import VerifiedTalmud.Catalog

namespace Talmud.SisterEffects
open Catalog
set_option autoImplicit false

def effects (p : Person) (m o s : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((m ↔ o) ∧ (o ↔ s))

theorem transfer (m o s : Prop) (x : effects «rabbi-shimon-b-lakish» m o s) : (m ↔ s) ∧ ¬ effects «rabbi-shimon-b-lakish» m o (¬s) := by
  unfold effects at *
  grind

theorem unique (m o s a b : Prop) (x : effects «rabbi-shimon-b-lakish» m o s) (y : effects «rabbi-shimon-b-lakish» m a b) : a=o ∧ b=s := by
  unfold effects at *
  grind

end Talmud.SisterEffects
