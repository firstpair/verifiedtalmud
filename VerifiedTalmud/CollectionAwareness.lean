import VerifiedTalmud.Catalog

namespace Talmud.CollectionAwareness
open Catalog

/- SOURCE: Horayot 3b:17–20.
MODELING: Test the objection to Simeon’s exemption through the two proposed ways a collection need not convey notice. Neither answer denies awareness by other means. -/

def objection (collection : Prop) (aware : Prop) := collection → aware

def qualified (p : Person) (collection : Prop) (absent : Prop) (unspecified : Prop) (aware : Prop) := p=«shimon-bar-yochai» ∧ (collection ∧ ¬absent ∧ ¬unspecified → aware)

theorem twoReplies (collection : Prop) (absent : Prop) (unspecified : Prop) (aware : Prop) : collection → ¬aware → (qualified «shimon-bar-yochai» collection absent unspecified aware ↔ absent ∨ unspecified) := by
  unfold qualified at *
  grind

theorem remainingCase (collection : Prop) (absent : Prop) (unspecified : Prop) (aware : Prop) : ¬absent → ¬unspecified → (qualified «shimon-bar-yochai» collection absent unspecified aware ↔ objection collection aware) := by
  unfold objection qualified at *
  grind

end Talmud.CollectionAwareness
