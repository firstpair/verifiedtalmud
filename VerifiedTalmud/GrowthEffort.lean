import VerifiedTalmud.Catalog

namespace Talmud.GrowthEffort
open Catalog

/- SOURCE: Nedarim 59b:2–3.
MODELING: Proposed qualification of Shimon ben Gamliel for growth after labor. Count original and new quantities separately. Exclude the special tithing objection. -/

def annulled (p : Person) (labor : Prop) (old : Nat) (growth : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (labor ∧ old<growth)

theorem criterion (labor : Prop) (old : Nat) (growth : Nat) (h : labor) : annulled «rabban-shimon-b-gamliel-(ii)» labor old growth ↔ old+growth<2*growth := by
  unfold annulled at *
  grind

theorem consequence (labor : Prop) (old : Nat) (growth : Nat) : annulled «rabban-shimon-b-gamliel-(ii)» labor old (growth+1) ∧ ¬annulled «rabban-shimon-b-gamliel-(ii)» labor old growth ↔ labor ∧ old=growth := by
  unfold annulled at *
  grind

end Talmud.GrowthEffort
