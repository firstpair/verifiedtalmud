import VerifiedTalmud.Catalog

namespace Talmud.FourteenthWindow
open Catalog

/- SOURCE: Zevachim 11b:18.
MODELING: Oshaya’s report that the entire daytime qualifies for timing on the fourteenth. Compare a noon opening, other conditions fixed. -/

def whole (p : Person) (dawn : Nat) (dusk : Nat) (moment : Nat) := p=«rabbi-oshaya» ∧ dawn≤moment ∧ moment<dusk

def late (noon : Nat) (dusk : Nat) (moment : Nat) := noon≤moment ∧ moment<dusk

theorem addedInterval (dawn : Nat) (noon : Nat) (dusk : Nat) (moment : Nat) : dawn<noon → noon<dusk → (whole «rabbi-oshaya» dawn dusk moment ∧ ¬late noon dusk moment ↔ dawn≤moment ∧ moment<noon) := by
  unfold whole late at *
  grind

theorem agreementAfterNoon (dawn : Nat) (noon : Nat) (dusk : Nat) (moment : Nat) : dawn≤noon → noon≤moment → (whole «rabbi-oshaya» dawn dusk moment ↔ late noon dusk moment) := by
  unfold whole late at *
  grind

end Talmud.FourteenthWindow
