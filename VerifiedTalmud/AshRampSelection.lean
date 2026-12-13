import VerifiedTalmud.Catalog

namespace Talmud.AshRampSelection
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:1:1.
MODELING: Restrict the original rule to two willing runners and compare the need for selection by lot after the reform. Times measure entry into the four cubits. -/

def automatic (firstTime : Nat) (secondTime : Nat) := firstTime<secondTime

def tieBreak (firstTime : Nat) (secondTime : Nat) := firstTime=secondTime

theorem unresolvedRace (firstTime : Nat) (secondTime : Nat) : ¬automatic firstTime secondTime ∧ ¬automatic secondTime firstTime ↔ tieBreak firstTime secondTime := by
  unfold automatic tieBreak at *
  grind

theorem reformScope (firstTime : Nat) (secondTime : Nat) : (automatic firstTime secondTime ∨ automatic secondTime firstTime) ↔ ¬tieBreak firstTime secondTime := by
  unfold automatic tieBreak at *
  grind

end Talmud.AshRampSelection
