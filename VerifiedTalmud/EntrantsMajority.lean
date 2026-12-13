import VerifiedTalmud.Catalog

namespace Talmud.EntrantsMajority
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 1:2:8.
MODELING: Lakish’s entrant majority and the ensuing question of first group or all. Assume two groups with accurate counts. -/

def initial (first : Nat) (yesFirst : Nat) := first<2*yesFirst

def allVote (p : Person) (first : Nat) (others : Nat) (yesFirst : Nat) (yesOthers : Nat) := p=«rabbi-shimon-b-lakish» ∧ first+others<2*(yesFirst+yesOthers)

theorem stablePooling (first : Nat) (others : Nat) (yesFirst : Nat) (yesOthers : Nat) : initial first yesFirst → others<2*yesOthers → allVote «rabbi-shimon-b-lakish» first others yesFirst yesOthers := by
  unfold initial allVote at *
  grind

theorem firstGroupReversal (first : Nat) (others : Nat) (yesFirst : Nat) (yesOthers : Nat) : initial first yesFirst → (¬allVote «rabbi-shimon-b-lakish» first others yesFirst yesOthers ↔ first+others≥2*yesFirst+2*yesOthers ∧ others>2*yesOthers) := by
  unfold initial allVote at *
  grind

end Talmud.EntrantsMajority
