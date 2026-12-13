import VerifiedTalmud.Catalog

namespace Talmud.FirstbornWaiver
open Catalog

/- SOURCE: Bava Batra 126a:8–9.
MODELING: Pappa and Pappi transmit different scopes in Rava’s name. Count additional firstborn value only, partitioned by field. -/

def partialLoss (p : Person) (field : Nat) (lost : Nat) := p=«rav-pappa» ∧ lost=field

def wholeLoss (p : Person) (field : Nat) (other : Nat) (lost : Nat) := p=«rav-pappi» ∧ lost=field+other

theorem coincidence (field : Nat) (other : Nat) (lost : Nat) : partialLoss «rav-pappa» field lost → (wholeLoss «rav-pappi» field other lost ↔ other=0) := by
  unfold partialLoss wholeLoss at *
  grind

theorem differenceRecovered (field : Nat) (other : Nat) (lost : Nat) : wholeLoss «rav-pappi» field other lost → lost-field=other ∧ (field<lost ↔ 0<other) := by
  unfold wholeLoss at *
  grind

end Talmud.FirstbornWaiver
