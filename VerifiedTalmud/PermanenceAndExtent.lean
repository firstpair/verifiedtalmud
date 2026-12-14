import VerifiedTalmud.Catalog

namespace Talmud.PermanenceAndExtent
open Catalog

/- SOURCE: Gittin 83b:21–23.
MODELING: Compare candidate distinctions in Rava’s question, prior to resolution. Duration concerns those released and extent concerns whether any personal exception remains. -/

def duration (p : Person) (permanent : Prop) := p=Person.eliezer ∧ permanent

def scopeRule (complete : Prop) := complete

theorem oppositeCases (permanent : Prop) (complete : Prop) : ¬(duration Person.eliezer permanent ↔ scopeRule complete) ↔ (complete ∧ ¬permanent) ∨ (permanent ∧ ¬complete) := by
  unfold duration scopeRule at *
  grind

theorem requiredRepair (permanent : Prop) (complete : Prop) : ¬(duration Person.eliezer permanent ↔ scopeRule complete) → ((duration Person.eliezer True ∧ scopeRule complete) ↔ ¬duration Person.eliezer permanent) := by
  unfold duration scopeRule at *
  grind

end Talmud.PermanenceAndExtent
