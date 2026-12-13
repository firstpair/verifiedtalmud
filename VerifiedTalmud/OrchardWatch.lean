import VerifiedTalmud.Catalog

namespace Talmud.OrchardWatch
open Catalog

/- SOURCE: Sukkah 26a:5–6.
MODELING: Compare Abaye's dwelling rationale and Rava's security rationale. Treat the stated heap case as removing the latter concern only. -/

def dwelling (p : Person) (residential : Prop) := p=abaye ∧ ¬residential

def security (p : Person) (risk : Prop) := p=rava ∧ risk

theorem diagnosticCase (residential : Prop) (risk : Prop) (heap : Prop) : (heap → ¬risk) → heap → (¬(dwelling abaye residential ↔ security rava risk) ↔ ¬residential) := by
  unfold dwelling security at *
  grind

theorem sharedExemption (residential : Prop) (risk : Prop) (heap : Prop) : (heap → ¬risk) → dwelling abaye residential → security rava risk → ¬heap ∧ ¬residential := by
  unfold dwelling security at *
  grind

end Talmud.OrchardWatch
