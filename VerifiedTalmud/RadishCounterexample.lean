import VerifiedTalmud.Catalog

namespace Talmud.RadishCounterexample
open Catalog

/- SOURCE: Berakhot 36a:13–15.
MODELING: Compare Shmuel’s initial hardening objection with the response concerning intended cultivation. Model the latter as sufficient here, not a universal blessing rule. -/

def objection (p : Person) (hardens : Prop) (ground : Prop) := p=«shmuel-(amora)» ∧ (hardens → ¬ground)

def reply (planted : Prop) (ground : Prop) := planted → ground

theorem radish (hardens : Prop) (planted : Prop) (ground : Prop) : hardens → planted → reply planted ground → ¬objection «shmuel-(amora)» hardens ground := by
  unfold objection reply at *
  grind

theorem palmGap  : reply False True ∧ reply False False ∧ ¬objection «shmuel-(amora)» True True := by
  unfold objection reply at *
  grind

end Talmud.RadishCounterexample
