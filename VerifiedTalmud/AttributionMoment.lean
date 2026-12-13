import VerifiedTalmud.Catalog

namespace Talmud.AttributionMoment
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 9:2:1–3.
MODELING: Compare Judah and the sages on whether the decisive cause is already present at the attributed act or arises later. Model the temporal criterion only, excluding physical details. -/

def attributionMoment (p : Person) (act : Nat) (cause : Nat) (later : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (cause≤act ∧ act<later)

theorem criterion (act : Nat) (cause : Nat) (later : Nat) (h : attributionMoment «rabbi-yehudah-b-ilai» act cause later) : ¬attributionMoment «rabbi-yehudah-b-ilai» act later later ∧ cause<later := by
  unfold attributionMoment at *
  grind

theorem consequence (cause : Nat) (later : Nat) : attributionMoment «rabbi-yehudah-b-ilai» cause cause later ↔ cause<later := by
  unfold attributionMoment at *
  grind

end Talmud.AttributionMoment
