import VerifiedTalmud.Catalog

namespace Talmud.ShallumOrdinalReconciliation
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:1:10.
MODELING: Use Yohanan's two rankings for Zedekiah and Shallum, referring to the same king. Compare the two orderings rather than asserting secular dates. -/

def ranks (p : Person) (birthRank : Nat) (reignRank : Nat) := p=«zedekiah» ∧ birthRank=3 ∧ reignRank=4

theorem differenceExplained (birthRank : Nat) (reignRank : Nat) (witness : Nat) : ranks «zedekiah» birthRank reignRank → reignRank=birthRank+1 ∧ ¬(witness=birthRank ∧ witness=reignRank) := by
  unfold ranks at *
  grind

theorem predecessorCounts (birthRank : Nat) (reignRank : Nat) (witness : Nat) : ranks «zedekiah» birthRank reignRank → reignRank-1=3 ∧ birthRank-1=2 ∧ (witness+1=birthRank → witness+2=reignRank) := by
  unfold ranks at *
  grind

end Talmud.ShallumOrdinalReconciliation
