import VerifiedTalmud.Catalog

namespace Talmud.BetrothalComparison
open Catalog

/- SOURCE: Sanhedrin 19b:12.
MODELING: Source and target concern transgressive betrothals of Michal to Palti and Merab to Adriel respectively. Use the comparison in the stated direction. -/

def precedent (p : Person) (source : Prop) := p=«mikhal» ∧ source

def transfer (p : Person) (source : Prop) (target : Prop) := p=«merab» ∧ (source → target)

theorem effectOfAnalogy (source : Prop) (target : Prop) : precedent «mikhal» source → transfer «merab» source target → target := by
  unfold precedent transfer at *
  grind

theorem limitOfAnalogy (target : Prop) : target → ∀ b : Prop, transfer «merab» b target := by
  unfold transfer at *
  grind

end Talmud.BetrothalComparison
