import VerifiedTalmud.Catalog

namespace Talmud.ReleaseOrRest
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 1:9:5.
MODELING: Compare the timing problem for Resh Lakish with a proposed delay until rest. Restrict to seed intended for sowing and assume rest follows release. The permission even after landing is a separate objection. -/

def early (p : Person) (released : Prop) := p=«rabbi-shimon-b-lakish» ∧ released

def delayed (rested : Prop) := rested

theorem flightInterval (released : Prop) (rested : Prop) : (rested → released) → (¬(early «rabbi-shimon-b-lakish» released ↔ delayed rested) ↔ released ∧ ¬rested) := by
  unfold early delayed at *
  grind

theorem whyDelayFails (released : Prop) (rested : Prop) : (rested → released) → rested → ¬(¬early «rabbi-shimon-b-lakish» released ∨ ¬delayed rested) := by
  unfold early delayed at *
  grind

end Talmud.ReleaseOrRest
