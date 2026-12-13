import VerifiedTalmud.Catalog

namespace Talmud.BroodingInterval
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:8:3.
MODELING: Locate the reported interval on the thirteenth through fifteenth, in hours. Compare Mana's inclusive day count with three elapsed days. Model an unobserved earlier start as possible only on Abun's spontaneous-sitting alternative. -/

def window (startHour : Nat) (endHour : Nat) := startHour<24 ∧ endHour<24

def extension (p : Person) (prior : Nat) (voluntary : Prop) := p=«rabbi-abun-jerusalem» ∧ (prior>0 → voluntary)

def elapsed (startHour : Nat) (endHour : Nat) (prior : Nat) := 72+startHour≤48+endHour+prior

theorem threeDatesFallShort (startHour : Nat) (endHour : Nat) (prior : Nat) (voluntary : Prop) : window startHour endHour → extension «rabbi-abun-jerusalem» prior voluntary → ¬voluntary → ¬elapsed startHour endHour prior := by
  unfold window extension elapsed at *
  grind

theorem missingStartingPremise (startHour : Nat) (endHour : Nat) (prior : Nat) : window startHour endHour → (extension «rabbi-abun-jerusalem» prior True ∧ elapsed startHour endHour prior ↔ prior≥24+startHour-endHour) ∧ (elapsed startHour endHour prior → prior>0) := by
  unfold window extension elapsed at *
  grind

end Talmud.BroodingInterval
