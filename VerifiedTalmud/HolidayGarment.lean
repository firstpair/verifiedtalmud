import VerifiedTalmud.Catalog

namespace Talmud.HolidayGarment
open Catalog
set_option autoImplicit false

def single (p : Person) (available : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ available = 1

def rotating (total worn : Nat) :=
  worn = 1 ∧ worn < total ∧ total ≤ 2

theorem reconcile (n : Nat) :
    rotating n 1 ↔ 1 < n ∧ single «rabbi-yochanan-b-napacha» (n-1) := by
  simp [rotating,single]
  omega

theorem literal (n w : Nat) (h : rotating n w) :
    ¬single «rabbi-yochanan-b-napacha» n ∧ single «rabbi-yochanan-b-napacha» (n-w) := by
  simp [single]
  unfold rotating at h
  omega

end Talmud.HolidayGarment
