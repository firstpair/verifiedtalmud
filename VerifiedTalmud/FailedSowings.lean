import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 9:9:2. Resh Lakish distinguishes a tested field after two failed plantings.
MODEL: Only the next sowing after one or two failures. No extrapolation to a fourth year.
-/
namespace Talmud.FailedSowings
open Catalog

def required (speaker : Person) (tested : Prop) (failures : Nat) :=
  failures = 1 ∨ (speaker = «rabbi-shimon-b-lakish» ∧ tested ∧ failures = 2)

theorem diagnostic (f : Nat) :
    (required «rabbi-shimon-b-lakish» True f ∧ ¬ required «rabbi-shimon-b-lakish» False f)
      ↔ f=2 := by
  simp [required]; omega

theorem identifies (f : Nat) (h : 1 ≤ f) (k : f ≤ 2) (t : Prop) :
    ¬ required «rabbi-shimon-b-lakish» t f ↔ ¬ t ∧ f=2 := by
  simp [required]; grind

theorem twoYears (t : Prop) :
    (∀ f, 1 ≤ f → f ≤ 2 → required «rabbi-shimon-b-lakish» t f) ↔ t := by
  constructor
  · intro h; simpa [required] using h 2 (by decide) (by decide)
  · intro h f hf he; simp [required,h]; omega

end Talmud.FailedSowings
