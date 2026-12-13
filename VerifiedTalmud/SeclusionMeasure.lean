import VerifiedTalmud.Catalog

namespace Talmud.SeclusionMeasure
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:2:6.
MODELING: Compare the duration measure in the answer with a possible longer measure suggested by the analogy to the separate rule reported in Rav's name. No claim of an actual act. -/

def duration (elapsed : Nat) (initial : Nat) := initial≤elapsed

def full (elapsed : Nat) (completion : Nat) := completion≤elapsed

theorem divergenceWindow (elapsed : Nat) (initial : Nat) (completion : Nat) : duration elapsed initial ∧ ¬full elapsed completion ↔ initial≤elapsed ∧ elapsed<completion := by
  unfold duration full at *
  grind

theorem strictSeparation (elapsed : Nat) (initial : Nat) (completion : Nat) : initial<completion → (∃ t, duration t initial ∧ ¬full t completion) ∧ (full elapsed completion → duration elapsed initial) := by
  unfold duration full
  intro h
  exact ⟨⟨initial, by grind⟩, by grind⟩

end Talmud.SeclusionMeasure
