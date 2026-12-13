import VerifiedTalmud.Catalog

namespace Talmud.PlaceTimeIntent
open Catalog

/- SOURCE: Menachot 26b:2.
MODELING: Alternative report shared by Rabbi Shimon. Restrict to one improper intention at a time. Liability concerns subsequent eating. -/

def invalid (p : Person) (place : Prop) (time : Prop) := p=«shimon-bar-yochai» ∧ (place ∨ time)

def liable (p : Person) (time : Prop) (ate : Prop) := p=«shimon-bar-yochai» ∧ time ∧ ate

theorem lesserConsequence (place : Prop) (time : Prop) (ate : Prop) : invalid «shimon-bar-yochai» place time → ¬(place ∧ time) → ate → (¬liable «shimon-bar-yochai» time ate ↔ place) := by
  unfold invalid liable at *
  grind

theorem independentOfEating (place : Prop) (time : Prop) : time → invalid «shimon-bar-yochai» place time ∧ ¬liable «shimon-bar-yochai» time False := by
  unfold invalid liable at *
  grind

end Talmud.PlaceTimeIntent
