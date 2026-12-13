import VerifiedTalmud.Catalog

namespace Talmud.MergedCourtyard
open Catalog

/- SOURCE: Eruvin 73a:10–12.
MODELING: Contrast a pooled contribution with the individual contributions in Rabba's reply about brothers taking their eruv elsewhere with outsiders present. Generalize the five-person count to a positive group and count portions. -/

def pooled (p : Person) (stock : Nat) := p=«rabbah-b-nachmani» ∧ 1≤stock

def individual (p : Person) (members : Nat) (stock : Nat) := p=«rabbah-b-nachmani» ∧ members≤stock

theorem rangeFavoringPooling (stock : Nat) : pooled «rabbah-b-nachmani» stock ∧ ¬individual «rabbah-b-nachmani» 5 stock ↔ 1≤stock ∧ stock≤4 := by
  unfold pooled individual at *
  grind

theorem whenRequirementsCoincide (members : Nat) : 0<members → ((∀ available : Nat, pooled «rabbah-b-nachmani» available ↔ individual «rabbah-b-nachmani» members available) ↔ members=1) := by
  unfold pooled individual
  intro h
  constructor
  · intro h₁
    have := h₁ 1
    grind
  · grind

end Talmud.MergedCourtyard
