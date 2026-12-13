import VerifiedTalmud.Catalog

namespace Talmud.RenewedSecurity
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:4:2.
MODELING: Use the readmission case reported by Zeira. Hold the secured amount constant and compare two alternative sources of payment according to renewal. -/

def charged (r : Person) (renew : Prop) (sum first later : Nat) := r=«rav-zera» ∧ ((renew ∧ later=sum ∧ first=0) ∨ (¬renew ∧ first=sum ∧ later=0))

theorem total (a : Prop) (n f l : Nat) (h : charged «rav-zera» a n f l) : f+l=n := by
  unfold charged at *
  grind

theorem diagnose (a : Prop) (n f l : Nat) (h : charged «rav-zera» a n f l) (k : n>0) : l>0 ↔ a := by
  unfold charged at *
  grind

end Talmud.RenewedSecurity
