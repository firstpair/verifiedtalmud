import VerifiedTalmud.Catalog

namespace Talmud.WagonMajorities
open Catalog

/- SOURCE: Ketubot 15b:1–3.
MODELING: Apply the two-majority explanation of Rav’s Sepphoris report. Variables count favorable and other persons in each population. -/

def market (p : Person) (residents : Nat) (neighbors : Nat) (travelers : Nat) (others : Nat) := p=rav ∧ residents>neighbors ∧ travelers>others

def pooled (residents : Nat) (neighbors : Nat) (travelers : Nat) (others : Nat) := residents+travelers>neighbors+others

theorem combinedConsequence (residents : Nat) (neighbors : Nat) (travelers : Nat) (others : Nat) : market rav residents neighbors travelers others → residents+travelers≥neighbors+others+2 := by
  unfold market at *
  grind

theorem poolingError (residents : Nat) (neighbors : Nat) (travelers : Nat) (others : Nat) : residents=neighbors → (pooled residents neighbors travelers others ∧ ¬market rav residents neighbors travelers others ↔ travelers>others) := by
  unfold market pooled at *
  grind

end Talmud.WagonMajorities
