import VerifiedTalmud.Catalog

namespace Talmud.EveryDwellingPlace
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:12:7.
MODELING: Test the reply to the second-tithe objection and Lakish’s nonredeemable dough question. Available means currently edible everywhere. Redeemable includes usability in all places after redemption. -/

def literalTest (available : Prop) (qualifies : Prop) := qualifies → available

def expanded (p : Person) (available : Prop) (redeemable : Prop) (qualifies : Prop) := p=«rabbi-shimon-b-lakish» ∧ (qualifies → available ∨ redeemable)

theorem whyRedemptionMatters (available : Prop) (redeemable : Prop) (qualifies : Prop) : expanded «rabbi-shimon-b-lakish» available redeemable qualifies ∧ ¬literalTest available qualifies ↔ qualifies ∧ ¬available ∧ redeemable := by
  unfold literalTest expanded at *
  grind

theorem remainingObjection (available : Prop) (redeemable : Prop) (qualifies : Prop) : ¬redeemable → (expanded «rabbi-shimon-b-lakish» available redeemable qualifies ↔ literalTest available qualifies) ∧ (¬available → expanded «rabbi-shimon-b-lakish» available redeemable qualifies → ¬qualifies) := by
  unfold literalTest expanded at *
  grind

end Talmud.EveryDwellingPlace
