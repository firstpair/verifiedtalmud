import VerifiedTalmud.Catalog

namespace Talmud.SeaRange
open Catalog

/- SOURCE: Eruvin 43b:11–12.
MODELING: Compare the two reported ranges of Gamliel’s tube. Use distances in cubits on each medium independently without reconstructing the device. -/

def seaRange (p : Person) (land : Nat) (sea : Nat) := p=«rabban-gamliel» ∧ (land≤2000 ∧ sea≤2000)

theorem criterion (land : Nat) (sea : Nat) (h : seaRange «rabban-gamliel» land sea) (k : Nat) : seaRange «rabban-gamliel» (land+k) (sea+k) ↔ k≤2000-max land sea := by
  unfold seaRange at *
  grind

theorem consequence (land : Nat) (sea : Nat) (h : land+sea=4000) : seaRange «rabban-gamliel» land sea ↔ land=2000 ∧ sea=2000 := by
  unfold seaRange at *
  grind

end Talmud.SeaRange
