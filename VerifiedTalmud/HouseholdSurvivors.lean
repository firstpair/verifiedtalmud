import VerifiedTalmud.Catalog

namespace Talmud.HouseholdSurvivors
open Catalog

/- SOURCE: Bava Kamma 83a:2–3.
MODELING: Rabban Shimon ben Gamliel describes two groups of five hundred and two survivors. Assume a partition of the thousand and no information about the survivors' study group. -/

def account (p : Person) (torah : Nat) (greek : Nat) (lostTorah : Nat) (lostGreek : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ torah=500 ∧ greek=500 ∧ lostTorah≤torah ∧ lostGreek≤greek ∧ lostTorah+lostGreek+2=1000

theorem lowerBoundInEachGroup (torah : Nat) (greek : Nat) (lostTorah : Nat) (lostGreek : Nat) : account «rabban-shimon-b-gamliel-(ii)» torah greek lostTorah lostGreek → 498≤lostTorah ∧ 498≤lostGreek := by
  unfold account at *
  grind

theorem equalLosses (torah : Nat) (greek : Nat) (lostTorah : Nat) (lostGreek : Nat) : account «rabban-shimon-b-gamliel-(ii)» torah greek lostTorah lostGreek → (lostTorah=lostGreek ↔ torah=lostTorah+1 ∧ greek=lostGreek+1) := by
  unfold account at *
  grind

end Talmud.HouseholdSurvivors
