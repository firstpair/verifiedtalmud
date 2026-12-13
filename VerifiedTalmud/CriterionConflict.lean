import VerifiedTalmud.Catalog

namespace Talmud.CriterionConflict
open Catalog

/- SOURCE: Yevamot 60b:8–9.
MODELING: Abstract Huna’s textual tension between a general classification and an exception involving actual history. Treat legal capacity as separate. -/

def blanket (category : Prop) := ¬category

def history (category : Prop) (actual : Prop) := ¬category ∧ ¬actual

def capacity (p : Person) (category : Prop) (eligible : Prop) := p=«rav-huna» ∧ ¬category ∧ ¬eligible

theorem initialSplit (category : Prop) (actual : Prop) : blanket category ∧ ¬history category actual ↔ ¬category ∧ actual := by
  unfold blanket history at *
  grind

theorem scopeOfSubstitution (category : Prop) (actual : Prop) (eligible : Prop) : ¬category → (¬(history category actual ↔ capacity «rav-huna» category eligible) ↔ ¬(actual ↔ eligible)) := by
  unfold history capacity at *
  grind

end Talmud.CriterionConflict
