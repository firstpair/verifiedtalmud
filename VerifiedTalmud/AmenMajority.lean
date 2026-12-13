import VerifiedTalmud.Catalog

namespace Talmud.AmenMajority
open Catalog

/- SOURCE: Berakhot 47a:7.
MODELING: Compare the last responder's completion with Hisda's majority test. Count each responder once in a positive group. -/

def majority (p : Person) (done : Nat) (pending : Nat) := p=«rav-chisda» ∧ pending<done

def allFinished (p : Person) (pending : Nat) := p=«rabbah-bar-bar-chanah» ∧ pending=0

theorem earlierStart (done : Nat) (pending : Nat) : majority «rav-chisda» done pending ∧ ¬allFinished «rabbah-bar-bar-chanah» pending ↔ 0<pending ∧ 2*pending<done+pending := by
  unfold majority allFinished at *
  grind

theorem smallestPossibleGroup (done : Nat) (pending : Nat) (total : Nat) : total=done+pending → majority «rav-chisda» done pending → ¬allFinished «rabbah-bar-bar-chanah» pending → 3≤total := by
  unfold majority allFinished at *
  grind

end Talmud.AmenMajority
