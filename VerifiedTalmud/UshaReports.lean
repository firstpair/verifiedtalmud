import VerifiedTalmud.Catalog

namespace Talmud.UshaReports
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:8:10.
MODELING: Rabban Shimon ben Gamliel contrasts the two recitations with Yavne. Use a stable comparison standard, leaving the contested dates unresolved. -/

def responses (p : Person) (firstMatches : Prop) (secondMatches : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ¬firstMatches ∧ secondMatches

def stable (firstMatches : Prop) (secondMatches : Prop) (sameForm : Prop) := sameForm → (firstMatches ↔ secondMatches)

theorem distinctRecitations (firstMatches : Prop) (secondMatches : Prop) (sameForm : Prop) : responses «rabban-shimon-b-gamliel-(ii)» firstMatches secondMatches → stable firstMatches secondMatches sameForm → ¬sameForm := by
  unfold responses stable at *
  grind

theorem standardAloneIsInsufficient (sameForm : Prop) : ¬sameForm → stable False True sameForm ∧ stable False False sameForm := by
  unfold stable at *
  grind

end Talmud.UshaReports
