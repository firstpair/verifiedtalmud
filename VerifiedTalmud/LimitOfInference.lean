import VerifiedTalmud.Catalog
/-! 69b:6. INFERENCE The seven days in Numbers 12:14 cap the proposed fourteen. Compare the proposed and capped values for any positive base. -/
namespace Talmud.LimitOfInference
open Catalog

def dayo (recipient : Person) (base proposed : Nat) :=
  if recipient = «moses» then min base proposed else proposed

theorem cap (base : Nat) : dayo «moses» base (2*base) = base := by simp [dayo]; omega

theorem excess (n : Nat) : 14 - dayo «moses» 7 n = 7 ↔ 7 ≤ n := by
  simp [dayo]; omega

theorem noDouble : dayo «moses» 7 14 = 7 ∧ dayo «moses» 7 14 ≠ 14 := by decide

end Talmud.LimitOfInference
