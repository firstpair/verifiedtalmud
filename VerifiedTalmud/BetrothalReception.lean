import VerifiedTalmud.Catalog

namespace Talmud.BetrothalReception
open Catalog
set_option autoImplicit false

def agency (p : Person) (s a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬s ∧ ¬a ∨ p=«rabbi-shimon-b-lakish» ∧ s ∧ a

theorem standing (s a : Prop) (x : agency «rabbi-yochanan-b-napacha» s a ∨ agency «rabbi-shimon-b-lakish» s a) : (s ↔ a) ∧ (a ↔ agency «rabbi-shimon-b-lakish» s a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold agency at *
  grind

theorem mixed (s a : Prop) : (¬agency «rabbi-yochanan-b-napacha» s a ∧ ¬agency «rabbi-shimon-b-lakish» s a) ↔ (s ↔ ¬a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold agency at *
  grind

end Talmud.BetrothalReception
