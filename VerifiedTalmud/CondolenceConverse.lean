import VerifiedTalmud.Catalog

namespace Talmud.CondolenceConverse
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:8:2.
MODELING: The reformulated exclusion is tested against the questioned converse concerning unrelated free persons. Relative is an additional test case, not a condition asserted by the text. -/

def bar (enslaved : Prop) (accepted : Prop) := enslaved → ¬accepted

def converse (enslaved : Prop) (accepted : Prop) := ¬enslaved → accepted

theorem unlicensedInference (enslaved : Prop) : ¬enslaved → bar enslaved False ∧ bar enslaved True ∧ ¬converse enslaved False := by
  unfold bar converse at *
  grind

theorem kinshipCountermodel (enslaved : Prop) (relative : Prop) (accepted : Prop) : (accepted ↔ ¬enslaved ∧ relative) → bar enslaved accepted ∧ (¬converse enslaved accepted ↔ ¬enslaved ∧ ¬relative) := by
  unfold bar converse at *
  grind

end Talmud.CondolenceConverse
