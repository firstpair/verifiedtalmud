import VerifiedTalmud.Catalog

namespace Talmud.TimingTheSale
open Catalog

/- SOURCE: Nedarim 86a:1–2.
MODELING: Test Yirmeya’s objection to the field analogy on the single axis of current power. The seller still controls the field before sale and lacks it after sale. Assume effectiveness on return requires that initial control. Leave other analogies open. -/

def analogy (p : Person) (retains : Prop) (canDedicate : Prop) := p=«rabbi-yirmeyah» ∧ (retains ↔ canDedicate)

def takesEffect (retains : Prop) (returns : Prop) := retains ∧ returns

theorem whyTheLaterComparisonFits (retains : Prop) (canDedicate : Prop) (returns : Prop) : analogy «rabbi-yirmeyah» retains canDedicate → ¬canDedicate → ¬takesEffect retains returns := by
  unfold analogy takesEffect at *
  grind

theorem dateOfSpeech (canDedicate : Prop) (returns : Prop) : ¬canDedicate → analogy «rabbi-yirmeyah» False canDedicate ∧ ¬analogy «rabbi-yirmeyah» True canDedicate ∧ (¬(takesEffect True returns ↔ takesEffect False returns) ↔ returns) := by
  unfold analogy takesEffect at *
  grind

end Talmud.TimingTheSale
