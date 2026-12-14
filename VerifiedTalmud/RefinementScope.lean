import VerifiedTalmud.Catalog

namespace Talmud.RefinementScope
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:1:14.
MODELING: Compare Yohanan’s restriction with Hoshaia’s question. Test the extra premise that avoiding loss requires refinement, without attributing it as a ruling. -/

def restriction (p : Person) (levite : Prop) (refined : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (refined → levite)

def premise (refined : Prop) (loses : Prop) := ¬loses → refined

theorem hiddenPremise (levite : Prop) (refined : Prop) (loses : Prop) : restriction «rabbi-yochanan-b-napacha» levite refined → ¬levite → ¬loses → ¬premise refined loses := by
  unfold restriction premise at *
  grind

theorem whatRestrictionLeavesOpen (levite : Prop) (refined : Prop) (loses : Prop) : ¬levite → ¬refined → restriction «rabbi-yochanan-b-napacha» levite refined ∧ (premise refined loses ↔ loses) := by
  unfold restriction premise at *
  grind

end Talmud.RefinementScope
