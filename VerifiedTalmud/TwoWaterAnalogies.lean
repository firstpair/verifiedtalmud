import VerifiedTalmud.Catalog

namespace Talmud.TwoWaterAnalogies
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:8:12.
MODELING: Test the challenge to exporting the restrictive reading reported by Reish Lakish to another occurrence of the phrase. The reply offers a preparation reading without deciding other grounds. -/

def transfer (p : Person) (parallel : Prop) (exclusive : Prop) := p=«rabbi-shimon-b-lakish» ∧ (parallel → exclusive)

def reply (parallel : Prop) (prepares : Prop) := parallel → prepares

theorem alternativeFunction (parallel : Prop) (exclusive : Prop) (prepares : Prop) : reply parallel prepares ∧ ¬transfer «rabbi-shimon-b-lakish» parallel exclusive ↔ parallel ∧ prepares ∧ ¬exclusive := by
  unfold transfer reply at *
  grind

theorem coexistence (parallel : Prop) (exclusive : Prop) (prepares : Prop) : parallel → (transfer «rabbi-shimon-b-lakish» parallel exclusive ∧ reply parallel prepares ↔ exclusive ∧ prepares) := by
  unfold transfer reply at *
  grind

end Talmud.TwoWaterAnalogies
