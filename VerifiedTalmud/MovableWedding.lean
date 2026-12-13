import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 8:3:1-2. The mishna distinguishes arrival and duration formulas. The Gemara asks whether a movable wedding counts as fixed.
MODEL: Assume a possible event interval and leave classification open.
-/
namespace Talmud.MovableWedding
open Catalog

def bound (fixed duration : Prop) (start finish now : Nat) := now<start ∨ (fixed ∧ duration ∧ now<finish)

theorem criterion (d : Prop) (s f t : Nat) :
    bound True d s f t ∧ ¬bound False d s f t ↔ d ∧ s≤t ∧ t<f := by
  simp [bound] at * <;> grind

theorem boundary (s f t : Nat) (_h : s≤f) :
    (bound True True s f t ↔ bound True False s f t) ↔ t<s ∨ f≤t := by
  simp [bound] at * <;> grind

end Talmud.MovableWedding
