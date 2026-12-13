import VerifiedTalmud.Catalog

namespace Talmud.BowingAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:9:8.
MODELING: Compare the initial consensus report and the subsequent extension of the dispute. Do not harmonize the two statements under Yohanan’s name. -/

def consensus (p : Person) (bowDisputed : Prop) (unanimous : Prop) := p=«rabbi-yochanan-b-napacha» ∧ unanimous ∧ ¬bowDisputed

def parallel (p : Person) (speechDisputed : Prop) (bowDisputed : Prop) := p=«rabbi-shimon-b-lakish» ∧ (speechDisputed ↔ bowDisputed)

theorem disputeTransmission (speechDisputed : Prop) (bowDisputed : Prop) (unanimous : Prop) : speechDisputed → parallel «rabbi-shimon-b-lakish» speechDisputed bowDisputed → ¬consensus «rabbi-yochanan-b-napacha» bowDisputed unanimous := by
  unfold consensus parallel at *
  grind

theorem necessaryDistinction (speechDisputed : Prop) (bowDisputed : Prop) (unanimous : Prop) : consensus «rabbi-yochanan-b-napacha» bowDisputed unanimous → (parallel «rabbi-shimon-b-lakish» speechDisputed bowDisputed ↔ ¬speechDisputed) := by
  unfold consensus parallel at *
  grind

end Talmud.BowingAnalogy
