import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 102b:2-10. Rav looks to the last expression, Naḥman to land ownership, Shmuel to the time of claim.
MODEL: Landlord’s extra charge in half-dinars for the additional month. Stage is zero at start, one in the middle and two at the end.
-/
namespace Talmud.LeapRentClaims
open Catalog

def charge (v : Person) (monthLast : Bool) (stage : Nat) :=
  if v=«shmuel-(amora)» then 2-stage
  else if v=«rav-nachman-b-yaakov» ∨ monthLast then 2 else 0

theorem allAgree (b : Bool) (t : Nat) :
    (charge «rav» b t=charge «shmuel-(amora)» b t ∧ charge «shmuel-(amora)» b t=charge «rav-nachman-b-yaakov» b t) ↔ b=true ∧ t=0 := by
  cases b <;> simp [charge,«rav»,«shmuel-(amora)»,«rav-nachman-b-yaakov»] <;> omega

theorem orderTest (t : Nat) :
    charge «rav» false t ≠ charge «rav» true t ∧ charge «rav-nachman-b-yaakov» false t = charge «rav-nachman-b-yaakov» true t := by
  simp [charge,«rav»,«shmuel-(amora)»,«rav-nachman-b-yaakov»]

theorem division (b : Bool) (t : Nat) :
    charge «shmuel-(amora)» b t=1 ↔ t=1 := by
  simp [charge]; omega

end Talmud.LeapRentClaims
