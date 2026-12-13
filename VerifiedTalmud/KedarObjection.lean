import VerifiedTalmud.Catalog

namespace Talmud.KedarObjection
open Catalog

/- SOURCE: Avodah Zarah 23b:1–3.
MODELING: For ordinary offerings test the suggestion of agreement against the permissive teaching with only the two proposed sources. -/

def accord (p : Person) (permitsEliezer : Prop) (permitsSages : Prop) := p=Person.eliezer ∧ ¬permitsEliezer ∧ (permitsSages ↔ permitsEliezer)

def author (permitsEliezer : Prop) (permitsSages : Prop) := permitsEliezer ∨ permitsSages

theorem attributionFailure (permitsEliezer : Prop) (permitsSages : Prop) : accord Person.eliezer permitsEliezer permitsSages → ¬author permitsEliezer permitsSages := by
  unfold accord author at *
  grind

theorem forcedDisagreement (permitsEliezer : Prop) (permitsSages : Prop) : ¬permitsEliezer → (author permitsEliezer permitsSages ↔ ¬accord Person.eliezer permitsEliezer permitsSages) := by
  unfold accord author at *
  grind

end Talmud.KedarObjection
