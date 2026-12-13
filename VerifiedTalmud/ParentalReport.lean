import VerifiedTalmud.Catalog

namespace Talmud.ParentalReport
open Catalog
set_option autoImplicit false

def fit (p : Person) (rule : Prop → Prop → Prop) :=
  (p = «rabbi-yehudah-b-ilai» → rule True False) ∧
  (p ≠ «rabbi-yehudah-b-ilai» → ¬rule False True ∧ ¬rule True False)

theorem notKnowledge (q : Person) (h : q ≠ «rabbi-yehudah-b-ilai») :
    ¬fit q (fun maternal _ => maternal) ∧
    ¬fit q (fun _ prior => ¬prior) ∧
    ¬fit q (fun maternal prior => maternal ∧ ¬prior) := by
  simp [fit,h]

theorem underdetermined :
    fit «rabbi-yehudah-b-ilai» (fun maternal _ => maternal) ∧
    fit «rabbi-yehudah-b-ilai» (fun _ prior => ¬prior) ∧
    (∃ a b : Prop, ¬(a ↔ ¬b)) := by
  exact ⟨by simp [fit], by simp [fit], True, True, by simp⟩

end Talmud.ParentalReport
