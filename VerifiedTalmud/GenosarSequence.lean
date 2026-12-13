import VerifiedTalmud.Catalog

namespace Talmud.GenosarSequence
open Catalog

/- SOURCE: Berakhot 44a:4.
MODELING: Order the events in the hyperbolic report of Reish Lakish's eating and Rabbi Yohanan's report to the household. Permit events in the same time unit. No physiological inference. -/

def episode (p : Person) (eating : Nat) (notice : Nat) (sent : Nat) (home : Nat) := p=«rabbi-shimon-b-lakish» ∧ eating≤notice ∧ sent≤home

def message (p : Person) (notice : Nat) (sent : Nat) := p=«rabbi-yochanan-b-napacha» ∧ notice≤sent

theorem sequenceBound (eating : Nat) (notice : Nat) (sent : Nat) (home : Nat) : episode «rabbi-shimon-b-lakish» eating notice sent home → message «rabbi-yochanan-b-napacha» notice sent → sent-notice≤home-eating := by
  unfold episode message at *
  grind

theorem whenEqual (eating : Nat) (notice : Nat) (sent : Nat) (home : Nat) : episode «rabbi-shimon-b-lakish» eating notice sent home → message «rabbi-yochanan-b-napacha» notice sent → (sent-notice=home-eating ↔ eating=notice ∧ sent=home) := by
  unfold episode message at *
  grind

end Talmud.GenosarSequence
