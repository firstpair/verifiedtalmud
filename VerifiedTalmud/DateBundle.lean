import VerifiedTalmud.Catalog

namespace Talmud.DateBundle
open Catalog

/- SOURCE: Bava Metzia 99b:2–5.
MODELING: Use Shmuel’s private-owner case with separately priced fifty-date cakes. Hold prices fixed and sum independent claims. Keep the consecrated case separate. -/

def appraisal (p : Person) (n : Nat) := if p=«shmuel-(amora)» then n*49 else 0

theorem gap (n : Nat) : 50*n-appraisal «shmuel-(amora)» n=n := by
  simp [appraisal]; omega

theorem injective (n m : Nat) : appraisal «shmuel-(amora)» n = appraisal «shmuel-(amora)» m ↔ n=m := by
  simp [appraisal] <;> omega

end Talmud.DateBundle
