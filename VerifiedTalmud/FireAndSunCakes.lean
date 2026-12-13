import VerifiedTalmud.Catalog

namespace Talmud.FireAndSunCakes
open Catalog

/- SOURCE: Jerusalem Talmud Challah 1:3:16.
MODELING: Compare the sun and fire cases only for fulfillment, keeping hallah separate. Test Lakish's reconciliation as adding a side-heat condition to the affirmative case. Use exclusive heat sources. -/

def cases (sun : Prop) (fire : Prop) := (sun ∨ fire) ∧ ¬(sun ∧ fire)

def plain (sun : Prop) (fire : Prop) (fulfills : Prop) := (sun → ¬fulfills) ∧ (fire → fulfills)

def restricted (p : Person) (sun : Prop) (fire : Prop) (sideHeat : Prop) (fulfills : Prop) := p=«rabbi-shimon-b-lakish» ∧ (sun → ¬fulfills) ∧ (fire ∧ sideHeat → fulfills)

theorem missingPremise (sun : Prop) (fire : Prop) (sideHeat : Prop) (fulfills : Prop) : cases sun fire → (restricted «rabbi-shimon-b-lakish» sun fire sideHeat fulfills ∧ ¬plain sun fire fulfills ↔ fire ∧ ¬sideHeat ∧ ¬fulfills) := by
  unfold cases plain restricted at *
  grind

theorem decisiveHeat (sun : Prop) (fire : Prop) (sideHeat : Prop) : cases sun fire → (¬(restricted «rabbi-shimon-b-lakish» sun fire sideHeat True ∧ restricted «rabbi-shimon-b-lakish» sun fire sideHeat False) ↔ sun ∨ sideHeat) := by
  unfold cases restricted at *
  grind

end Talmud.FireAndSunCakes
