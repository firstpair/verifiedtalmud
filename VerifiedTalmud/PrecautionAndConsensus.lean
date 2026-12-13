import VerifiedTalmud.Catalog

namespace Talmud.PrecautionAndConsensus
open Catalog

/- SOURCE: Nedarim 33b:5.
MODELING: Treat Rava's all-authorities reading as requiring no dissent on the limited case. Model Hoshaya's stated precaution as extending restriction even there. -/

def claim (p : Person) (allAgree : Prop) (unrestricted : Prop) := p=rava ∧ (allAgree → unrestricted)

def objection (precaution : Prop) (unrestricted : Prop) := precaution → ¬unrestricted

theorem pressureOnConsensus (allAgree : Prop) (precaution : Prop) (unrestricted : Prop) : claim rava allAgree unrestricted → objection precaution unrestricted → precaution → ¬allAgree := by
  unfold claim objection at *
  grind

theorem underdetermination (allAgree : Prop) (precaution : Prop) : claim rava allAgree True ∧ objection precaution True ∧ claim rava allAgree False ∧ objection precaution False ↔ ¬allAgree ∧ ¬precaution := by
  unfold claim objection at *
  grind

end Talmud.PrecautionAndConsensus
