import VerifiedTalmud.Catalog

namespace Talmud.LoafRedemptionContrast
open Catalog

/- SOURCE: Menachot 47a:8–9.
MODELING: Read Abaye's incomplete sanctity and Rava's non-permission through the stated test of redemption. Both readings are taken to exclude eating in the cited case. -/

def ab (p : Person) (complete : Prop) (edible : Prop) (transfers : Prop) := p=abaye ∧ ¬complete ∧ ¬edible ∧ ¬transfers

def ra (p : Person) (edible : Prop) (transfers : Prop) := p=rava ∧ ¬edible ∧ transfers

theorem decisiveObservation (complete : Prop) (edible : Prop) (transfers : Prop) : ab abaye complete edible transfers ∨ ra rava edible transfers → ¬edible ∧ (transfers ↔ ra rava edible transfers) := by
  unfold ab ra at *
  grind

theorem partialClassification (complete : Prop) (edible : Prop) (transfers : Prop) : ab abaye complete edible transfers ∨ ra rava edible transfers → complete → transfers ∧ ra rava False True := by
  unfold ab ra at *
  grind

end Talmud.LoafRedemptionContrast
