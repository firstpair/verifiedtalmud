import VerifiedTalmud.Catalog
/-! 54b:10–11. Interpret the restoration test for dried flesh over one full day. Compare only the ordinary measure of flesh. -/
namespace Talmud.SoakingWindow
open Catalog

def passes (p : Person) (fromHour restored : Nat) := p = «rabbi-yose-b-chalafta» ∧ restored ≤ fromHour+24
theorem shift (s t d : Nat) : passes «rabbi-yose-b-chalafta» (s+d) (t+d) ↔ passes «rabbi-yose-b-chalafta» s t := by
  simp [passes]; omega
theorem cutoff (s t : Nat) :
    (passes «rabbi-yose-b-chalafta» s t ∧ ¬ passes «rabbi-yose-b-chalafta» s (t+1)) ↔ t = s+24 := by
  simp [passes]; omega

end Talmud.SoakingWindow
