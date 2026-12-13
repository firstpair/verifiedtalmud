import VerifiedTalmud.Catalog

namespace Talmud.GiftTiming
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 4:2:7.
MODELING: Test Jonah’s untithed-fruit reconciliation against reading the gift in parallel with the fourth-year case. The transfer cannot be both stages at once. -/

def proposal (p : Person) (tevel : Prop) := p=«rabbi-yonah» ∧ tevel

def stages (tevel : Prop) (actualTithe : Prop) := tevel → ¬actualTithe

def analogy (parallel : Prop) (actualTithe : Prop) := parallel → actualTithe

theorem costOfReconciliation (tevel : Prop) (parallel : Prop) (actualTithe : Prop) : proposal «rabbi-yonah» tevel → stages tevel actualTithe → analogy parallel actualTithe → ¬parallel := by
  unfold proposal stages analogy at *
  grind

theorem alternativeReferent (tevel : Prop) (parallel : Prop) (actualTithe : Prop) : stages tevel actualTithe → analogy parallel actualTithe → parallel → actualTithe ∧ ¬proposal «rabbi-yonah» tevel := by
  unfold proposal stages analogy at *
  grind

end Talmud.GiftTiming
