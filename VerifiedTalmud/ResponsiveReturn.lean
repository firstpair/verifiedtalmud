import VerifiedTalmud.Catalog

namespace Talmud.ResponsiveReturn
open Catalog
set_option autoImplicit false

def reply (p : Person) (i r : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (r ↔ i) ∨ p=«rabbi-yehoshua-b-hananyah» ∧ (¬i → r)

theorem futureTurn (i r : Prop) (x : ¬i) : (reply «rabbi-eliezer-b-hyrcanus» i r ↔ ¬r) ∧ (reply «rabbi-yehoshua-b-hananyah» i r ↔ r) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold reply at *
  grind

theorem reconcile (i r : Prop) (x : reply «rabbi-yehoshua-b-hananyah» i r) (y : ¬i) : reply «rabbi-eliezer-b-hyrcanus» True r ∧ ¬reply «rabbi-eliezer-b-hyrcanus» i r := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold reply at *
  grind

end Talmud.ResponsiveReturn
