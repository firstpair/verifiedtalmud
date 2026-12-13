import VerifiedTalmud.Catalog

namespace Talmud.FinderKnowledge
open Catalog
set_option autoImplicit false

def knowledge (p : Person) (i f n : Prop) := p=«shimon-b-azzai» ∧ ((n ↔ ¬i ∧ ¬f))

theorem correction (i f n : Prop) (x : knowledge «shimon-b-azzai» i f n) : (¬n ↔ (i ∧ ¬f) ∨ (¬i ∧ f) ∨ (i ∧ f)) := by
  unfold knowledge at *
  grind

theorem omission (i f n : Prop) (x : knowledge «shimon-b-azzai» i f n) : (¬n ∧ (i ↔ f) ↔ i ∧ f) := by
  unfold knowledge at *
  grind

end Talmud.FinderKnowledge
