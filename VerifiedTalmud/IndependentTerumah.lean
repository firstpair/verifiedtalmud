import VerifiedTalmud.Catalog

namespace Talmud.IndependentTerumah
open Catalog

/- SOURCE: Shabbat 142a:12–13.
MODELING: Test the proposed explanation of Yehuda through Eliezer's view that the terumah is already distinct. Assume removing an already distinct measure does not improve the status of the ordinary remainder. -/

def view (p : Person) (separated : Prop) := p=Person.eliezer ∧ separated

def bridge (separated : Prop) (altered : Prop) := separated → ¬altered

def objection (obstacle : Prop) (altered : Prop) := altered ∧ (altered → obstacle)

theorem undercuttingRepair (separated : Prop) (obstacle : Prop) (altered : Prop) : view Person.eliezer separated → bridge separated altered → ¬objection obstacle altered := by
  unfold view bridge objection at *
  grind

theorem whichPremiseFails (separated : Prop) (obstacle : Prop) (altered : Prop) : objection obstacle altered → view Person.eliezer separated → ¬bridge separated altered ∧ obstacle := by
  unfold view bridge objection at *
  grind

end Talmud.IndependentTerumah
