import VerifiedTalmud.Catalog

namespace Talmud.WildernessDates
open Catalog
set_option autoImplicit false

/-! DISPUTE isolate Rav Hisda's chronological objection.
MODEL markers 10 and 11 without reconstructing the full calendar. -/
def supports (p : Person) (date : Nat) :=
  p = «rabbi-bannaah» ∧ date = 11

def precedes (whenCounted date : Nat) := whenCounted < date

theorem distinguishing_marker (n : Nat) :
    (precedes n 11 ∧ ¬precedes n 10) ↔ n = 10 := by
  unfold precedes
  omega

theorem matching_test (n : Nat) :
    (∀ d, d = 10 ∨ d = 11 → (supports «rabbi-bannaah» d ↔ precedes n d)) ↔ n = 10 := by
  simp [supports,precedes]
  omega

theorem no_shared_marker :
    ¬∃ n, precedes n 10 ∧ (∀ d, d = 10 ∨ d = 11 →
      (supports «rabbi-bannaah» d ↔ precedes n d)) := by
  rintro ⟨n,h,k⟩
  have := (matching_test n).mp k
  unfold precedes at h
  omega

end Talmud.WildernessDates
