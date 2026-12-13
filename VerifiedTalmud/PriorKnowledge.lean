import VerifiedTalmud.Catalog

namespace Talmud.PriorKnowledge
open Catalog
set_option autoImplicit false

/- Only the final inadvertence qualification, applied to the adjacent Levite case. -/
def stands (p : Person) (knew deliberate : Bool) :=
  !deliberate && (!(p = «rabbi-yehudah-b-ilai») || !knew)

theorem reversal (k d : Bool) :
    stands «rabbi-yehudah-b-ilai» k d ≠ (!d) ↔ k = true ∧ d = false := by
  cases k <;> cases d <;> decide

theorem ignorance (k d : Bool) (h : stands «rabbi-yehudah-b-ilai» k d = true) :
    k = false ∧ d = false := by
  simp [stands] at h
  exact h.symm

end Talmud.PriorKnowledge
