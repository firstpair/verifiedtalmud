import VerifiedTalmud.Catalog

namespace Talmud.StudyErrors
open Catalog
set_option autoImplicit false

/- Two directions explicitly reclassified. Count only those two classes.
   These are homiletic classifications, not legal penalties. -/
def totals (via : Person) (scholarMistake layIntent raw adjusted : Nat) :=
  via = «rabbi-yehudah-b-ilai» ∧ raw = layIntent ∧ adjusted = scholarMistake

theorem cancellation (a b r s : Nat) (h : totals «rabbi-yehudah-b-ilai» a b r s) :
    (s = r ↔ a = b) ∧ (s > r ↔ a > b) := by
  obtain ⟨_,rfl,rfl⟩ := h
  simp

theorem same_raw (n : Nat) :
    ∃ a b r s t, totals «rabbi-yehudah-b-ilai» a b r s ∧
      totals «rabbi-yehudah-b-ilai» (a+n+1) b r t ∧ t > s+n :=
  ⟨0,1,1,0,n+1,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,by omega⟩,by omega⟩

theorem fixed_population (a b r s : Nat) (h : totals «rabbi-yehudah-b-ilai» a b r s) :
    (s > r ↔ 2*s > a+b) ∧ r+s = a+b := by
  obtain ⟨_,rfl,rfl⟩ := h
  omega

end Talmud.StudyErrors
