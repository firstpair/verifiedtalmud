import VerifiedTalmud.Catalog

namespace Talmud.SharedAim
open Catalog

/- SOURCE: Sotah 8b:3.
MODELING: Model the reported agreement with Nahman's principle and disagreement over which burden weighs more, using abstract strict preference scores. No actual ruling is evaluated. -/

def preferA (shame : Nat) (pain : Nat) := shame<pain

def preferB (shame : Nat) (pain : Nat) := pain<shame

theorem undecidedTie (shame : Nat) (pain : Nat) : ¬preferA shame pain ∧ ¬preferB shame pain ↔ shame=pain := by
  unfold preferA preferB at *
  grind

theorem switchingJudgments (shame : Nat) (pain : Nat) : preferA shame pain → ∀ n : Nat, preferB (shame+n) pain ↔ pain-shame<n := by
  unfold preferA preferB at *
  grind

end Talmud.SharedAim
