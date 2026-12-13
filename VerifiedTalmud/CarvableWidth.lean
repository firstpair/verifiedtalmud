import VerifiedTalmud.Catalog

namespace Talmud.CarvableWidth
open Catalog

/- SOURCE: Eruvin 11b:16–17.
MODELING: Assume the stated three-handbreadth supports and ten-handbreadth arch. Compare attainable and actual clear width at the required height. -/

def virtualWidth (p : Person) (width : Nat) (spare : Nat) := p=«rabbi-meir» ∧ 4≤width+spare

def actual (width : Nat) := 4≤width

theorem minimumCarving (width : Nat) (spare : Nat) : virtualWidth «rabbi-meir» width spare ∧ ¬actual width ↔ width<4 ∧ 4-width≤spare := by
  unfold virtualWidth actual at *
  grind

theorem toleranceOfLoss (width : Nat) (spare : Nat) (loss : Nat) : width<4 → virtualWidth «rabbi-meir» width spare → (virtualWidth «rabbi-meir» width (spare-loss) ↔ loss≤width+spare-4) := by
  unfold virtualWidth at *
  grind

end Talmud.CarvableWidth
