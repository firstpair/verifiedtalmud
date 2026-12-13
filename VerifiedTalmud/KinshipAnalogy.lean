import VerifiedTalmud.Catalog

namespace Talmud.KinshipAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:5:4.
MODELING: Paternal includes a shared father, as opposed to a maternal-only brother. Compare the paternal scope in the first derivation and Ishmael’s route through eventual permission. Inside marks inclusion in the particular verse. -/

def direct (paternal : Prop) (inside : Prop) := inside ↔ paternal

def parallelRule (p : Person) (later : Prop) (inside : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (inside ↔ later)

def kinship (paternal : Prop) (later : Prop) := later ↔ paternal

theorem chainOfAnalogies (paternal : Prop) (later : Prop) (inside : Prop) : kinship paternal later → (direct paternal inside ↔ parallelRule «rabbi-yishmael-b-elisha» later inside) := by
  unfold direct parallelRule kinship at *
  grind

theorem diagnosticDisagreement (paternal : Prop) (later : Prop) (inside : Prop) : direct paternal inside → paternal → ¬parallelRule «rabbi-yishmael-b-elisha» later inside → inside ∧ ¬later := by
  unfold direct parallelRule at *
  grind

end Talmud.KinshipAnalogy
