import VerifiedTalmud.Catalog

namespace Talmud.ReportedWeights
open Catalog

/- SOURCE: Gittin 56b:16.
MODELING: Represent the two narrative weight reports in common integral subdivisions without imposing any conversion factor. Treat each as exact for comparison only. -/

def pinchas (p : Person) (sela : Nat) (weight : Nat) := p=«rabbi-pinchas-b-arova» ∧ weight=2*sela

def other (litra : Nat) (weight : Nat) := weight=2*litra

theorem compatibility (sela : Nat) (litra : Nat) (weight : Nat) : pinchas «rabbi-pinchas-b-arova» sela weight → (other litra weight ↔ sela=litra) := by
  unfold pinchas other at *
  grind

theorem discrepancy (sela : Nat) (litra : Nat) (weight : Nat) : pinchas «rabbi-pinchas-b-arova» sela weight → sela<litra → weight<2*litra ∧ 2*litra-weight=2*(litra-sela) := by
  unfold pinchas at *
  grind

end Talmud.ReportedWeights
