import VerifiedTalmud.Catalog

namespace Talmud.IntendedMeal
open Catalog
set_option autoImplicit false

def requires (p : Person) (forgive : Prop → Prop → Prop) := p=«rabbi-akiva» ∧ forgive True False ∧ (forgive True False → forgive True True)

theorem intended (f : Prop → Prop → Prop) (h : requires «rabbi-akiva» f) (a : Prop) : f True a := by
  by_cases x : a
  · rw [propext (iff_true_intro x)]
    exact h.2.2 h.2.1
  · rw [propext (iff_false_intro x)]
    exact h.2.1

theorem limits : ¬requires «rabbi-akiva» (fun _ actual => actual) ∧ requires «rabbi-akiva» (fun intent _ => intent) ∧ requires «rabbi-akiva» (fun _ _ => True) := by
  simp [requires]

end Talmud.IntendedMeal
