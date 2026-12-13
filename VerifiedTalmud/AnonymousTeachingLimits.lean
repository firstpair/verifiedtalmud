import VerifiedTalmud.Catalog

namespace Talmud.AnonymousTeachingLimits
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:11:7.
MODELING: Compare the two qualifications attributed to Aha without combining them. The first, reported by Samuel bar Inaya, excludes a dispute alongside the anonymous rule. The second excludes an individual against the Sages. -/

def adjacency (p : Person) (anonymous : Prop) (adjacent : Prop) := p=«rebbi-samuel-b-inaya» ∧ anonymous ∧ ¬adjacent

def authority (anonymous : Prop) (againstSages : Prop) := anonymous ∧ ¬againstSages

theorem firstAlone (anonymous : Prop) (adjacent : Prop) (againstSages : Prop) : adjacency «rebbi-samuel-b-inaya» anonymous adjacent ∧ ¬authority anonymous againstSages ↔ anonymous ∧ ¬adjacent ∧ againstSages := by
  unfold adjacency authority at *
  grind

theorem agreementTest (anonymous : Prop) (adjacent : Prop) (againstSages : Prop) : anonymous → ((adjacency «rebbi-samuel-b-inaya» anonymous adjacent ↔ authority anonymous againstSages) ↔ (adjacent ↔ againstSages)) := by
  unfold adjacency authority at *
  grind

end Talmud.AnonymousTeachingLimits
