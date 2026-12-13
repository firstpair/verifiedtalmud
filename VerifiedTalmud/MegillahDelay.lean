import VerifiedTalmud.Catalog

namespace Talmud.MegillahDelay
open Catalog
set_option autoImplicit false

def restart (p : Person) (duration pause : Nat) :=
  p = «rav-yosef-b-chiyya» ∧ duration ≤ pause

theorem variable_gap (duration elapsed pause : Nat) :
    (duration-elapsed ≤ pause ∧ ¬restart «rav-yosef-b-chiyya» duration pause) ↔
    pause < duration ∧ duration-pause ≤ elapsed := by
  simp [restart]
  omega

theorem invariance_cost (duration elapsed : Nat) (hd : duration > 0) :
    (∀ pause, restart «rav-yosef-b-chiyya» duration pause ↔ duration-elapsed ≤ pause)
      ↔ elapsed = 0 := by
  constructor
  · intro h
    have e := h (duration-elapsed)
    unfold restart at e
    omega
  · rintro rfl p
    simp [restart]

theorem last_unit (n : Nat) (h : 0 < n) :
    ¬restart «rav-yosef-b-chiyya» n (n-1) ∧ restart «rav-yosef-b-chiyya» n n := by
  simp [restart]
  omega

end Talmud.MegillahDelay
