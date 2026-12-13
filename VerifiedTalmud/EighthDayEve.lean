import VerifiedTalmud.Catalog
/-! 17b:7. Model only the stated concession. The burial date is day one and Saturday is the eve of the Festival. -/
namespace Talmud.EighthDayEve
open Catalog

def concession (p : Person) (burial saturday festival : Nat) :=
  p = «rav-chisda» ∧ saturday = burial+7 ∧ festival = saturday+1
theorem preceding (b s f : Nat) (h : concession «rav-chisda» b s f) :
    s-1 = b+6 ∧ f = b+8 ∧ s-1+2 = f := by
  simp [concession] at h; omega
theorem reconstruct (b f : Nat) : (∃ s, concession «rav-chisda» b s f) ↔ f = b+8 := by
  simp [concession]

end Talmud.EighthDayEve
