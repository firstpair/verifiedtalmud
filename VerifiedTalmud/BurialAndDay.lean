import VerifiedTalmud.Catalog

namespace Talmud.BurialAndDay
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 2:1:6.
MODELING: Initial contrast only. Count time from death to but excluding the burial or end-of-day endpoint. The later report restricting Rabbi is separate. -/

def rabbiRule (p : Person) (burial : Nat) (now : Nat) := p=rabi ∧ now<burial

def dayRule (dusk : Nat) (now : Nat) := now<dusk

theorem earlyBurial (burial : Nat) (dusk : Nat) (now : Nat) : dayRule dusk now ∧ ¬rabbiRule rabi burial now ↔ burial≤now ∧ now<dusk := by
  unfold rabbiRule dayRule at *
  grind

theorem delayedBurial (burial : Nat) (dusk : Nat) (now : Nat) : rabbiRule rabi burial now ∧ ¬dayRule dusk now ↔ dusk≤now ∧ now<burial := by
  unfold rabbiRule dayRule at *
  grind

end Talmud.BurialAndDay
