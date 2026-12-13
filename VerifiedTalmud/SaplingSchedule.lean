import VerifiedTalmud.Catalog

namespace Talmud.SaplingSchedule
open Catalog

/- SOURCE: Ketubot 105a:4.
MODELING: Use Yose’s two valuations for severed saplings and assume independent awards add. No rates for other ages. -/

def award (p : Person) (young : Nat) (older : Nat) (sum : Nat) (total : Nat) := p=«rabbi-yose-b-chalafta» ∧ total=young+older ∧ sum=2*young+4*older

theorem recoverOlderTrees (young : Nat) (older : Nat) (sum : Nat) (total : Nat) : award «rabbi-yose-b-chalafta» young older sum total → sum-2*total=2*older := by
  unfold award at *
  grind

theorem sharpLimits (young : Nat) (older : Nat) (sum : Nat) (total : Nat) : award «rabbi-yose-b-chalafta» young older sum total → (sum=4*total ↔ young=0) ∧ (sum=2*total ↔ older=0) := by
  unfold award at *
  grind

end Talmud.SaplingSchedule
