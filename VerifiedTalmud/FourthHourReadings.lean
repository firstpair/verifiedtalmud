import VerifiedTalmud.Catalog

namespace Talmud.FourthHourReadings
open Catalog

/- SOURCE: Berakhot 26b:15.
MODELING: Leave the dilemma about Rabbi Yehuda's morning cutoff open. Start counting ticks at dawn and use equal positive hours. The exclusive reading omits the entire fourth hour. No later resolution is assumed. -/

def included (p : Person) (tick : Nat) (unitSize : Nat) := p=«rabbi-yehudah-b-ilai» ∧ tick<4*unitSize

def excluded (p : Person) (tick : Nat) (unitSize : Nat) := p=«rabbi-yehudah-b-ilai» ∧ tick<3*unitSize

theorem windowOfDispute (tick : Nat) (unitSize : Nat) : (included «rabbi-yehudah-b-ilai» tick unitSize ∧ ¬excluded «rabbi-yehudah-b-ilai» tick unitSize) ↔ 3*unitSize≤tick ∧ tick<4*unitSize := by
  unfold included excluded at *
  grind

theorem lengthOfDisputedInterval (tick : Nat) (unitSize : Nat) : included «rabbi-yehudah-b-ilai» tick unitSize → ¬excluded «rabbi-yehudah-b-ilai» tick unitSize → ∃ off : Nat, off<unitSize ∧ tick=3*unitSize+off ∧ ∀ alt : Nat, tick=3*unitSize+alt → alt=off := by
  unfold included excluded
  intro h e
  refine ⟨tick-3*unitSize, ?_, ?_, ?_⟩ <;> grind

end Talmud.FourthHourReadings
