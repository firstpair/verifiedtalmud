import VerifiedTalmud.Catalog

namespace Talmud.SurplusAndExclusion
open Catalog

/- SOURCE: Zevachim 103a:10–11.
MODELING: Contrast Nahman's proposed exclusion for surplus-funded offerings with Hamnuna's challenge from retraction. Distinguish logical agreement with a reported view from its availability as continuing support. -/

def reading (p : Person) (surplus : Prop) (excluded : Prop) := p=«rav-nachman-b-yaakov» ∧ (surplus → excluded)

def older (p : Person) (surplus : Prop) (priests : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (surplus → ¬priests)

def support (surplus : Prop) (priests : Prop) (retracted : Prop) := ¬retracted ∧ (surplus → ¬priests)

theorem effectOfRetraction (surplus : Prop) (priests : Prop) (retracted : Prop) : older «rabbi-yehudah-b-ilai» surplus priests ∧ ¬support surplus priests retracted ↔ retracted ∧ (surplus → ¬priests) := by
  unfold older support at *
  grind

theorem matchingInterpretations (surplus : Prop) (excluded : Prop) (priests : Prop) : (excluded ↔ ¬priests) → (reading «rav-nachman-b-yaakov» surplus excluded ↔ older «rabbi-yehudah-b-ilai» surplus priests) := by
  unfold reading older at *
  grind

end Talmud.SurplusAndExclusion
