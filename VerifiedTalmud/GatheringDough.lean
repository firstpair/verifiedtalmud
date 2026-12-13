import VerifiedTalmud.Catalog

namespace Talmud.GatheringDough
open Catalog

/- SOURCE: Pesachim 45b:12–14.
MODELING: Fix the two half-olive portions linked by a strand. In Ulla's two settings, the household risk comes from possible gathering, independently of whether actual gathering has occurred. Test lifting both pieces, not just one. -/

def joint (p : Person) (leftLifts : Prop) (rightLifts : Prop) := p=«shmuel-(amora)» ∧ leftLifts ∧ rightLifts

def removal (p : Person) (house : Prop) (leftLifts : Prop) (rightLifts : Prop) := p=«ulla» ∧ (house ∨ (leftLifts ∧ rightLifts))

theorem extraCases (house : Prop) (leftLifts : Prop) (rightLifts : Prop) : removal «ulla» house leftLifts rightLifts ∧ ¬joint «shmuel-(amora)» leftLifts rightLifts ↔ house ∧ (¬leftLifts ∨ ¬rightLifts) := by
  unfold joint removal at *
  grind

theorem riskAndActuality (house : Prop) (leftLifts : Prop) (rightLifts : Prop) (gathered : Prop) : removal «ulla» house leftLifts rightLifts ∧ ¬(joint «shmuel-(amora)» leftLifts rightLifts ∨ (house ∧ gathered)) ↔ house ∧ ¬gathered ∧ (¬leftLifts ∨ ¬rightLifts) := by
  unfold joint removal at *
  grind

end Talmud.GatheringDough
