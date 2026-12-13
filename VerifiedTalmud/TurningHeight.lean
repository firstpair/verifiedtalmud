import VerifiedTalmud.Catalog

namespace Talmud.TurningHeight
open Catalog

/- SOURCE: Bava Kamma 29b:13–15.
MODELING: Model the low turn described by Ashi and Rava in whole handbreadths. Distinguish the wording argument from facts about other lifts. -/

def lowTurn (p : Person) (height : Nat) := (p=«rav-ashi» ∨ p=rava) ∧ height<3

theorem edge (h : Nat) : lowTurn «rav-ashi» h ∧ ¬lowTurn rava (h+1) ↔ h=2 := by
  unfold lowTurn at *
  grind

theorem margin (h d : Nat) (k : lowTurn rava h) : ¬lowTurn «rav-ashi» (h+d) ↔ d≥3-h := by
  unfold lowTurn at *
  grind

end Talmud.TurningHeight
