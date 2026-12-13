import VerifiedTalmud.Catalog

namespace Talmud.MixedDoughTiming
open Catalog

/- SOURCE: Jerusalem Talmud Challah 3:1:4.
MODELING: Compare the two proposed triggers for mixed dough. No ruling about their order or the two normative levels is inferred. -/

def rolling (rolled : Nat) (now : Nat) := rolled≤now

def compact (compacted : Nat) (now : Nat) := compacted≤now

theorem interimWindow (rolled : Nat) (compacted : Nat) (now : Nat) : rolling rolled now ∧ ¬compact compacted now ↔ rolled≤now ∧ now<compacted := by
  unfold rolling compact at *
  grind

theorem observationOverTime (rolled : Nat) (compacted : Nat) : (∀ n : Nat, rolling rolled n ↔ compact compacted n) ↔ rolled=compacted := by
  unfold rolling compact
  constructor
  · intro h; have x := h rolled; have y := h compacted; grind
  · grind

end Talmud.MixedDoughTiming
