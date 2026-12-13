import VerifiedTalmud.Catalog

namespace Talmud.GroupAndPersistence
open Catalog

/- SOURCE: Berakhot 63b:12–14.
MODELING: Test the two homiletic readings jointly as necessary conditions for acquisition and retention respectively. Devotion represents Reish Lakish's figure of speech. Retention presupposes acquisition. -/

def company (acquired : Prop) (group : Prop) := acquired → group

def effort (p : Person) (retained : Prop) (devoted : Prop) := p=«rabbi-shimon-b-lakish» ∧ (retained → devoted)

def prior (acquired : Prop) (retained : Prop) := retained → acquired

theorem combinedRequirements (acquired : Prop) (retained : Prop) (group : Prop) (devoted : Prop) : company acquired group → effort «rabbi-shimon-b-lakish» retained devoted → prior acquired retained → retained → group ∧ devoted := by
  unfold company effort prior at *
  grind

theorem failureLocalized (acquired : Prop) (retained : Prop) (group : Prop) (devoted : Prop) : acquired → group → (¬(company acquired group ∧ effort «rabbi-shimon-b-lakish» retained devoted ∧ prior acquired retained) ↔ retained ∧ ¬devoted) := by
  unfold company effort prior at *
  grind

end Talmud.GroupAndPersistence
