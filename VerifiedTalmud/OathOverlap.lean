import VerifiedTalmud.Catalog

namespace Talmud.OathOverlap
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:3:2.
MODELING: Compare whether the oath applies to an item with an existing prohibition. Let broad indicate that the oath includes permitted food as well. Assume ordinary oath validity otherwise. -/

def binds (p : Person) (prior : Prop) (broad : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (¬prior ∨ broad)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (¬prior))

theorem contrast (prior : Prop) (broad : Prop) : binds «rabbi-yochanan-b-napacha» prior broad ∧ ¬binds «rabbi-shimon-b-lakish» prior broad ↔ prior ∧ broad := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold binds; grind

theorem intersection (prior : Prop) (broad : Prop) : binds «rabbi-yochanan-b-napacha» prior broad ∧ binds «rabbi-shimon-b-lakish» prior broad ↔ ¬prior := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold binds; grind

end Talmud.OathOverlap
