import VerifiedTalmud.Catalog

namespace Talmud.SixthHourObjection
open Catalog

/- SOURCE: Pesachim 12b:2–3.
MODELING: Take equal positive hour lengths with elapsed ticks from dawn. Compare the two eating limits with the sixth-hour permission suggested by the challenge to Abaye's explanation, not a final ruling. -/

def meir (p : Person) (tick : Nat) (width : Nat) := p=«rabbi-meir» ∧ tick<5*width

def yehuda (p : Person) (tick : Nat) (width : Nat) := p=«rabbi-yehudah-b-ilai» ∧ tick<4*width

def hypothesis (p : Person) (tick : Nat) (width : Nat) := p=abaye ∧ tick<6*width

theorem twoSuccessiveIntervals (tick : Nat) (width : Nat) : (meir «rabbi-meir» tick width ∧ ¬yehuda «rabbi-yehudah-b-ilai» tick width ↔ 4*width≤tick ∧ tick<5*width) ∧ (hypothesis abaye tick width ∧ ¬meir «rabbi-meir» tick width ↔ 5*width≤tick ∧ tick<6*width) := by
  unfold meir yehuda hypothesis at *
  grind

theorem equalLengths (tick : Nat) (width : Nat) : (meir «rabbi-meir» tick width ∧ ¬yehuda «rabbi-yehudah-b-ilai» tick width) ↔ (hypothesis abaye (tick+width) width ∧ ¬meir «rabbi-meir» (tick+width) width) := by
  unfold meir yehuda hypothesis at *
  grind

end Talmud.SixthHourObjection
