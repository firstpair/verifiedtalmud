import VerifiedTalmud.Catalog

namespace Talmud.MortalityAttribution
open Catalog

/- SOURCE: Gittin 28a:15.
MODELING: Use Abaye's reconciliation by assigning Meir's disregard of death risk to the first case and Yehuda's concern to the second. -/

def firstCase (p : Person) (riskA : Prop) := p=«rabbi-meir» ∧ ¬riskA

def secondCase (p : Person) (riskB : Prop) := p=«rabbi-yehudah-b-ilai» ∧ riskB

def unified (riskA : Prop) (riskB : Prop) := riskA ↔ riskB

theorem oneRuleCannotSuffice (riskA : Prop) (riskB : Prop) : firstCase «rabbi-meir» riskA → secondCase «rabbi-yehudah-b-ilai» riskB → ¬unified riskA riskB := by
  unfold firstCase secondCase unified at *
  grind

theorem whyOrderMatters (riskA : Prop) (riskB : Prop) : ¬unified riskA riskB → (firstCase «rabbi-meir» riskA ↔ secondCase «rabbi-yehudah-b-ilai» riskB) := by
  unfold firstCase secondCase unified at *
  grind

end Talmud.MortalityAttribution
