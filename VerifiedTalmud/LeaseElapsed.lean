import VerifiedTalmud.Catalog

namespace Talmud.LeaseElapsed
open Catalog

/- SOURCE: Bava Metzia 103a:3–4.
MODELING: Start from Rava’s report of Rav Nahman accepting the landlord’s five of ten years. Assume continuous occupation after the finding and no renewal. The loan analogy is challenged. -/

def remaining (r p : Person) (elapsed : Nat) := if r=rava ∧ p=«rav-nachman-b-yaakov» then 10-(5+elapsed) else 0

theorem exhaust (n : Nat) : remaining rava «rav-nachman-b-yaakov» n=0 ↔ n≥5 := by
  simp [remaining]; omega

theorem gap (n : Nat) (h : n≤5) : 10-n-remaining rava «rav-nachman-b-yaakov» n=5 := by
  simp [remaining]; omega

end Talmud.LeaseElapsed
