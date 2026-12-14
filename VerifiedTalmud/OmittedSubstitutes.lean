import VerifiedTalmud.Catalog

namespace Talmud.OmittedSubstitutes
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 1:1:4.
MODELING: Count proposed examples, not accepted substitutes. Each of the three omissions has three examples, as does the additional question on heave. -/

def initial (valuation : Nat) (exchange : Nat) (dedication : Nat) := valuation=3 ∧ exchange=3 ∧ dedication=3

def grouped (valuation : Nat) (exchange : Nat) (dedication : Nat) (heave : Nat) := valuation+exchange+dedication=3*heave

theorem extensionCost (valuation : Nat) (exchange : Nat) (dedication : Nat) (heave : Nat) : initial valuation exchange dedication → heave=3 → valuation+exchange+dedication=9 ∧ valuation+exchange+dedication+heave=12 := by
  unfold initial at *
  grind

theorem recoveringTheComparison (valuation : Nat) (exchange : Nat) (dedication : Nat) (heave : Nat) : initial valuation exchange dedication → (grouped valuation exchange dedication heave ↔ heave=3) := by
  unfold initial grouped at *
  grind

end Talmud.OmittedSubstitutes
