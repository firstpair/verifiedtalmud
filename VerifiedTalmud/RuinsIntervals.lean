import VerifiedTalmud.Catalog

namespace Talmud.RuinsIntervals
open Catalog

/- SOURCE: Eruvin 21a:11–12.
MODELING: Test two consecutive gaps between the ruins shown to Rav Hisda. Measure in thirds of a cubit, taking seventy and two thirds as inclusive. Do not introduce huts as qualifying sites. -/

def chain (firstGap : Nat) (secondGap : Nat) := firstGap≤212 ∧ secondGap≤212

def singleGap (firstGap : Nat) (secondGap : Nat) := firstGap+secondGap≤212

theorem combinedLimit (firstGap : Nat) (secondGap : Nat) : chain firstGap secondGap → firstGap+secondGap≤424 ∧ (firstGap+secondGap=424 ↔ firstGap=212 ∧ secondGap=212) := by
  unfold chain at *
  grind

theorem intermediateSiteMatters (firstGap : Nat) (secondGap : Nat) : firstGap≤212 → (chain firstGap secondGap ∧ ¬singleGap firstGap secondGap ↔ 212-firstGap<secondGap ∧ secondGap≤212) := by
  unfold chain singleGap at *
  grind

end Talmud.RuinsIntervals
