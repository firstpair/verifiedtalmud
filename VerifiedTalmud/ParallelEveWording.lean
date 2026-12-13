import VerifiedTalmud.Catalog

namespace Talmud.ParallelEveWording
open Catalog

/- SOURCE: Beitzah 12b:14–17.
MODELING: Test Abaye's proposed inference from the festival-eve wording against the reply about parallel phrasing. On the reply only an independently motivated restriction supports the negative inference. -/

def objection (p : Person) (eveMention : Prop) (festivalAllowed : Prop) := p=abaye ∧ (eveMention → ¬festivalAllowed)

def reply (eveMention : Prop) (parallel : Prop) (festivalAllowed : Prop) := eveMention ∧ ¬parallel → ¬festivalAllowed

def license (p : Person) (festivalAllowed : Prop) := p=rava ∧ festivalAllowed

theorem reconciliationRequiresAParallel (eveMention : Prop) (parallel : Prop) (festivalAllowed : Prop) : eveMention → license rava festivalAllowed → reply eveMention parallel festivalAllowed → parallel ∧ ¬objection abaye eveMention festivalAllowed := by
  unfold objection reply license at *
  grind

theorem parallelCannotEstablishPermission (eveMention : Prop) (parallel : Prop) : parallel → reply eveMention parallel True ∧ reply eveMention parallel False := by
  unfold reply at *
  grind

end Talmud.ParallelEveWording
