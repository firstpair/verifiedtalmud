import VerifiedTalmud.Catalog

namespace Talmud.TeachingOrder
open Catalog

/- SOURCE: Eruvin 13b:11.
MODELING: Use positions in a lesson with zero denoting omission. Contrast teaching both with placing the rival school first. Do not identify either school with its founder. -/

def both (own : Nat) (rival : Nat) := 0<own ∧ 0<rival

def precedence (own : Nat) (rival : Nat) := 0<rival ∧ rival<own

theorem strictStrengthening (own : Nat) (rival : Nat) : (precedence own rival → both own rival) ∧ (both 1 2 ∧ ¬precedence 1 2) := by
  unfold both precedence at *
  grind

theorem uniqueDirection (own : Nat) (rival : Nat) : both own rival → own≠rival → (¬precedence own rival ↔ precedence rival own) := by
  unfold both precedence at *
  grind

end Talmud.TeachingOrder
