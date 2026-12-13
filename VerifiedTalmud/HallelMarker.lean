import VerifiedTalmud.Catalog

namespace Talmud.HallelMarker
open Catalog
set_option autoImplicit false

def account (p : Person) (marker whole sung : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ marker ≤ whole ∧ sung < marker

theorem no_repeat (m w s : Nat) (h : account «rabbi-yehudah-b-ilai» m w s) :
    s < w ∧ w-s ≥ m-s := by
  unfold account at h
  omega

theorem weak_converse (m w : Nat) (h : m < w) :
    ∃ s, s < w ∧ ¬account «rabbi-yehudah-b-ilai» m w s := by
  exact ⟨m,h,by simp [account]⟩

end Talmud.HallelMarker
