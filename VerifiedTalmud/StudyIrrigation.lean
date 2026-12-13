import VerifiedTalmud.Catalog

namespace Talmud.StudyIrrigation
open Catalog
set_option autoImplicit false

def lesson (p : Person) (w n k : Nat) := p=«rav-shimi-b-ashi» ∧ (w≤n+k)

theorem relief (w n k : Nat) (x : lesson «rav-shimi-b-ashi» w n k) (h : n<w) : 0<k ∧ w-n≤k ∧ ¬lesson «rav-shimi-b-ashi» w n 0 := by
  unfold lesson at *
  grind

theorem tight (w n k : Nat) (x : lesson «rav-shimi-b-ashi» w n k) (h : 0<k) : (¬lesson «rav-shimi-b-ashi» w n (k-1) ↔ w=n+k) ∧ lesson «rav-shimi-b-ashi» w (n+1) (k-1) := by
  unfold lesson at *
  grind

end Talmud.StudyIrrigation
