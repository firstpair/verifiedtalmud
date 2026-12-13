import VerifiedTalmud.Catalog

namespace Talmud.SixtyfoldPlot
open Catalog

/- SOURCE: Bava Kamma 58b:9–10.
MODELING: Use the answer's sixtyfold comparison rather than separate valuation of the damaged plot. Take the plot as one or two equal-area units and include it in the compared field. -/

def scale (plot : Nat) (field : Nat) (remaining : Nat) := field=60*plot ∧ remaining+plot=field

def cases (plot : Nat) := plot=1 ∨ plot=2

theorem recoveringTheCase (plot : Nat) (field : Nat) (remaining : Nat) : scale plot field remaining → (cases plot ↔ field=60 ∨ field=120) := by
  unfold scale cases at *
  grind

theorem undamagedPortion (plot : Nat) (field : Nat) (remaining : Nat) : scale plot field remaining → cases plot → remaining=59*plot ∧ field<2*remaining := by
  unfold scale cases at *
  grind

end Talmud.SixtyfoldPlot
