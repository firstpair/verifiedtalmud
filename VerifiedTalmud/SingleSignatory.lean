import VerifiedTalmud.Catalog

namespace Talmud.SingleSignatory
open Catalog

/- SOURCE: Gittin 10a:9–10.
MODELING: Test the proposed application of Rabban Shimon ben Gamliel's observance criterion to divorce documents against the cited one-witness limit. Leave the identity of the unqualified Elazar open. -/

def singleSignatory (p : Person) (n : Nat) (trust : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (trust ∧ 1≤n ∧ n≤2)

theorem criterion (n : Nat) (trust : Prop) : singleSignatory «rabban-shimon-b-gamliel-(ii)» n trust ∧ n≠1 ↔ trust ∧ n=2 := by
  unfold singleSignatory at *
  grind

theorem consequence (trust : Prop) : singleSignatory «rabban-shimon-b-gamliel-(ii)» 1 trust ↔ singleSignatory «rabban-shimon-b-gamliel-(ii)» 2 trust := by
  unfold singleSignatory at *
  grind

end Talmud.SingleSignatory
