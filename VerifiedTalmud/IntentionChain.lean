import VerifiedTalmud.Catalog

namespace Talmud.IntentionChain
open Catalog

/- SOURCE: Zevachim 47a:7–10.
MODELING: Read the Gemara's comparisons as implications between positions on borrowed intent in three domains. Preserve its refusal to infer the converses. -/

def outer (p : Person) (sabbath : Prop) (foreign : Prop) := p=«rabbi-shimon-b-elazar» ∧ (sabbath → foreign)

def inner (p : Person) (foreign : Prop) (temple : Prop) := p=Person.eliezer ∧ (foreign → temple)

theorem indirectCommitment (sabbath : Prop) (foreign : Prop) (temple : Prop) : outer «rabbi-shimon-b-elazar» sabbath foreign → inner Person.eliezer foreign temple → sabbath → temple ∧ foreign := by
  unfold outer inner at *
  grind

theorem strictIntermediatePossibility (sabbath : Prop) (foreign : Prop) (temple : Prop) : (outer «rabbi-shimon-b-elazar» sabbath foreign ∧ inner Person.eliezer foreign temple ∧ ¬(foreign → sabbath)) ↔ (¬sabbath ∧ foreign ∧ temple) := by
  unfold outer inner at *
  grind

end Talmud.IntentionChain
