import VerifiedTalmud.Catalog

namespace Talmud.MarketSignalsReading
open Catalog

/- SOURCE: Taanit 24b:3–4.
MODELING: Treat Rav Yehuda's contrasting judgments from bread wasting and a queue for dates as stage-specific. Test the extra assumption of a single unchanging supply state. -/

def bread (p : Person) (plenty : Prop) := p=«rav-yehudah-b-yechezkel» ∧ plenty

def dates (p : Person) (famine : Prop) := p=«rav-yehudah-b-yechezkel» ∧ famine

def constantState (breadTime : Nat) (datesTime : Nat) (plenty : Prop) (famine : Prop) := breadTime=datesTime → (plenty ↔ ¬famine)

theorem distinctOccasions (breadTime : Nat) (datesTime : Nat) (plenty : Prop) (famine : Prop) : bread «rav-yehudah-b-yechezkel» plenty → dates «rav-yehudah-b-yechezkel» famine → constantState breadTime datesTime plenty famine → breadTime≠datesTime := by
  unfold bread dates constantState at *
  grind

theorem minimalRevision (breadTime : Nat) (datesTime : Nat) (plenty : Prop) (famine : Prop) : bread «rav-yehudah-b-yechezkel» plenty → dates «rav-yehudah-b-yechezkel» famine → breadTime≤datesTime → (constantState breadTime datesTime plenty famine ↔ ∃ t, breadTime<t ∧ t≤datesTime) := by
  unfold bread dates constantState
  intro h d ord
  constructor
  · intro h; exact ⟨datesTime, by grind⟩
  · rintro ⟨t,ht⟩; grind

end Talmud.MarketSignalsReading
