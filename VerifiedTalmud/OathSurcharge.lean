import VerifiedTalmud.Catalog

namespace Talmud.OathSurcharge
open Catalog

/- SOURCE: Bava Kamma 65b:2–5.
MODELING: Normalize principal to four units. Rava’s repeated admissions each contribute one quarter. Match aggregate additions with the penalty component. Compare a single admission with four. -/

def covers (p : Person) (unit count penalty : Nat) := p=rava ∧ count*unit=penalty

theorem unique (u n : Nat) (k : 0<u) : covers rava u n (4*u) ↔ n=4 := by
  simp [covers, Nat.mul_right_cancel_iff k]

theorem gap (u a b : Nat) (h : covers rava u 1 a) (k : covers rava u 4 b) : b-a=3*a := by
  simp [covers] at h k; omega

end Talmud.OathSurcharge
