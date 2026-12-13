import VerifiedTalmud.Catalog
/-! 10b:14. Detect Rava’s particular puzzle, leaving the unmentioned dispositions open. -/
namespace Talmud.RememberedErrand
open Catalog

def cited (p : Person) (owner agent : Bool) :=
  p = «rava» ∧ owner = true ∧ agent = false
theorem mismatch (a b : Bool) (h : cited «rava» a b) : a ≠ b ∧ ¬ cited «rava» b a := by
  simp [cited] at *; grind
theorem distinguish (a b : Bool) : (cited «rava» a b ∨ cited «rava» b a) ↔ a ≠ b := by
  cases a <;> cases b <;> simp [cited]

end Talmud.RememberedErrand
