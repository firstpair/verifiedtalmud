import VerifiedTalmud.Catalog

namespace Talmud.PresumptionTestimony
open Catalog

/- SOURCE: Yevamot 64b:9–12.
MODELING: Use the first baraita's attribution only as a hypothesis, as the reverse is also transmitted. Prior counts pooled family occurrences where pooling is granted. The issue is what can be inferred from a reported decision at three, without any practical recommendation. -/

def early (p : Person) (prior : Nat) := p=rabi ∧ 2≤prior

def late (p : Person) (prior : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ 3≤prior

theorem discriminatingCount (prior : Nat) : early rabi prior ∧ ¬late «rabban-shimon-b-gamliel-(ii)» prior ↔ prior=2 := by
  unfold early late at *
  grind

theorem insufficientTestimony (prior : Nat) : 3≤prior → early rabi prior ∧ late «rabban-shimon-b-gamliel-(ii)» prior ∧ early rabi (prior-1) ∧ (¬late «rabban-shimon-b-gamliel-(ii)» (prior-1) ↔ prior=3) := by
  unfold early late at *
  grind

end Talmud.PresumptionTestimony
