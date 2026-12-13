import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryCup
open Catalog

/- SOURCE: Zevachim 111b:12–13.
MODELING: Rava’s proposed ordinary-vessel dispute only. Hold the final location outside. Under Shimon the analogous inside preparation also counts. The competing view counts only the outside preparation. -/

def additional (p : Person) (inside : Nat) (outside : Nat) := p=rava ∧ (outside<inside+outside)

theorem criterion (inside : Nat) (outside : Nat) : additional rava inside outside ↔ 0<inside := by
  unfold additional at *
  grind

theorem consequence (inside : Nat) (outside : Nat) (k : Nat) : additional rava inside (outside+k) ↔ additional rava inside outside := by
  unfold additional at *
  grind

end Talmud.OrdinaryCup
