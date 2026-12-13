import VerifiedTalmud.Catalog

namespace Talmud.WitnessedPrivacy
open Catalog
set_option autoImplicit false

def objection (p : Person) (m w : Prop) := p=«shmuel-(amora)» ∧ (m ∧ ¬w)

theorem test (m w : Prop) (h : objection «shmuel-(amora)» m w) : m ∧ ¬w ∧ ¬objection «shmuel-(amora)» m True ∧ ¬objection «shmuel-(amora)» False w := by
  unfold objection at *
  grind

theorem contrast (m w : Prop) (h : objection «shmuel-(amora)» m w) (s : Prop) (a : s → w) : ¬s ∧ m := by
  unfold objection at *
  grind

end Talmud.WitnessedPrivacy
