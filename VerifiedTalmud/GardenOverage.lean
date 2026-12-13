import VerifiedTalmud.Catalog

namespace Talmud.GardenOverage
open Catalog
set_option autoImplicit false

/- All areas measured in a common unit, q units per bet rova.
   Tolerance t is the contractual one, already computed for the plot. -/
def account (t excess : Nat) := if excess ≤ t then 0 else excess
def land (p : Person) (q t excess : Nat) :=
  p = «rabbi-akiva» ∧ q ≤ account t excess

theorem garden (q t n : Nat) (h : 0<q) :
    land «rabbi-akiva» q t n ∧ account t n < 2*q ↔ t<n ∧ q≤n ∧ n<2*q := by
  unfold land account
  split <;> simp <;> omega

theorem jump (q t : Nat) (h : 0<q) :
    ¬ land «rabbi-akiva» q t t ∧ (land «rabbi-akiva» q t (t+1) ↔ q≤t+1) ∧
    account t (t+1) = t+1 := by
  simp [land,account,show ¬t+1 ≤ t by omega] <;> omega

end Talmud.GardenOverage
